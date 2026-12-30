/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigVfprintf
public import VerifiedLibraries.Musl.Proofs.F128.Top
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpBridge

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCore
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigLeaves
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigPopArg
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas

/-!
# Top-Level Zig 0.17.1 / Musl 1.2.5 `printf_core` / `vfprintf` / `vsnprintf` / `snprintf` API
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigTop`)

Wires the complete verified Zig 0.17.1 / musl 1.2.5 formatted-output call graph
(`__towrite`, `sn_write`, `__fwritex`, `pad`, `pop_arg`, `printf_core` Pass 1 & Pass 2,
`vfprintf`, `vsnprintf`, `snprintf`) over `ZigSnprintfPlacement` / `ZigSnprintfCtx` and
arbitrary caller atom bundles (`ZigSnprintfAtomBundle`), parameterized only on external
`memset`, `memcpy`, and `strnlen` (`zigStrnlenSpec` is definitionally equal to
`VerifiedLibraries.Musl.strnlenSpec`).

Exports both the full generalized API (`zig_printf_core_pass{1,2}_bundle_ok`,
`zig_{vfprintf,vsnprintf,snprintf}_{full,bundle}_ok`) and turnkey compatibility specs:
- `vsnprintfCoreSpec` (`zig_vsnprintf_core_{ok,bundle_ok}`)
- `cVsnprintfEbufBoundedSpec` (`zig_vsnprintf_ebuf_bounded_{ok,bundle_ok}`)
- `snprintfTokensSpec` (`zig_snprintf_tokens_{ok,bundle_ok}`)
- `snprintfStrSpec` / `snprintfPrecStrSpec` (`zig_snprintf_{str,prec_str}_{ok,bundle_ok}`)
- `zigSnprintfOlStartSpec` (`zig_snprintf_ol_start_{ok,bundle_ok}`)
- `zigSnprintfU04XSpec` (`zig_snprintf_u04X_{ok,bundle_ok}`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure

/-! ## 1. Internal `AbiCallOk` Weakening & Bundle Helpers -/

private theorem abiCallOk_weaken_ex {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {α : Type _} (specOf : α → AbiSpec)
    (hStack : ∀ a, (specOf a).stackNeed ≤ spec.stackNeed)
    (hOk : ∀ a, AbiCallOk onExit entry ctx (specOf a) .sysv)
    (hPre : ∀ rb : MachineRegs,
      spec.pre rb ⊢ ∃ₛ (a : α), (specOf a).pre rb ∗
        ∀ₛ (rb' : MachineRegs), ((specOf a).post rb rb' -∗ spec.post rb rb')) :
    AbiCallOk onExit entry ctx spec .sysv := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hPre rb)))) ?_
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (a : α), (specOf a).pre rb ∗ ∀ₛ rb', ((specOf a).post rb rb' -∗ spec.post rb rb')) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (Entails.of_eq (sepExists_sepConj_left _ _))) ?_
  refine Reaches.exists_left fun a => ?_
  have hCall := (AbiCallOk.def_iff.mp (hOk a)) rb cap hsp (Nat.le_trans (hStack a) hcap)
  have hFramed := Reaches.frame (∀ₛ rb', ((specOf a).post rb rb' -∗ spec.post rb rb')) hCall
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hFramed
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜pc' = rb.x30⌝ ∗
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ (specOf a).post rb rb') ∗
     (∀ₛ rb', ((specOf a).post rb rb' -∗ spec.post rb rb')))) ?_
  refine sepConj_mono (Entails.refl _)
    (Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun rb' => ?_))
  refine Entails.trans (by sep_perm : _ ⊢
    ((∀ₛ r, ((specOf a).post rb r -∗ spec.post rb r)) ∗ (specOf a).post rb rb') ∗
    (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap)) ?_
  refine Entails.trans (sepConj_mono
    (Entails.trans (sepConj_mono (sepForall_elim _ rb') (Entails.refl _)) (sepImp_elim (Entails.refl _)))
    (Entails.refl _)) ?_
  exact Entails.trans (by sep_perm) (sepExists_intro _ rb')

private theorem abiCallOk_weaken_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (inner : AbiSpec) (F : MachineRegs → SepProp)
    (hStack : inner.stackNeed ≤ spec.stackNeed)
    (hOk : AbiCallOk onExit entry ctx inner .sysv)
    (hPre : ∀ rb, spec.pre rb ⊢ inner.pre rb ∗ F rb)
    (hPost : ∀ rb rb', inner.post rb rb' ∗ F rb ⊢ spec.post rb rb') :
    AbiCallOk onExit entry ctx spec .sysv := by
  refine abiCallOk_weaken_ex (α := Unit) (fun _ => inner) (fun _ => hStack) (fun _ => hOk) fun rb => ?_
  refine Entails.trans (hPre rb) ?_
  refine Entails.trans ?_
    (sepExists_intro (fun _ : Unit => inner.pre rb ∗ ∀ₛ rb', (inner.post rb rb' -∗ spec.post rb rb')) ())
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
  exact Entails.trans (by sep_perm : F rb ∗ inner.post rb rb' ⊢ inner.post rb rb' ∗ F rb) (hPost rb rb')

private theorem bundle_idMap_printfCore (b : ZigSnprintfAtomBundle) :
    b.idMap zigPrintfCoreAtom.id = b.printf_core.id := by
  unfold ZigSnprintfAtomBundle.idMap zigPrintfCoreAtom zigSnprintfAtomId zigVsnprintfAtomId
    zigSnWriteAtomId zigVfprintfAtomId zigPrintfCoreAtomId; rfl

private theorem bundle_idMap_snWrite (b : ZigSnprintfAtomBundle) :
    b.idMap zigSnWriteAtom.id = b.sn_write.id := by
  unfold ZigSnprintfAtomBundle.idMap zigSnWriteAtom zigSnprintfAtomId zigVsnprintfAtomId
    zigSnWriteAtomId; rfl

private theorem snTruncate_last_nul {bufCap : Nat} (hPos : bufCap > 0) (out : List (BitVec 8)) :
    (snTruncate bufCap out).getLast? = some 0#8 := by
  rw [snTruncate_pos (by omega : 1 ≤ bufCap)]; simp

/-! ## 2. Full Canonical & Bundle Call-Graph Theorems -/

/-- Arbitrary-atom bundle Pass-1 (`f = 0`) theorem for `printf_core`. -/
public theorem zig_printf_core_pass1_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (fmtAddr apAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (items : List FmtItem) :
    AbiCallOk onExit (pl.atomAddr b.printf_core.id) ctx
      (zigPrintfCorePass1Spec fmtAddr apAddr nlArgAddr nlTypeAddr fmtDq items) .sysv := by
  have hAddr : pl.atomAddr b.printf_core.id =
      (remapAtomPlacement b.idMap pl).atomAddr zigPrintfCoreAtom.id := by
    simp [remapAtomPlacement, bundle_idMap_printfCore]
  rw [hAddr]
  exact zig_printf_core_pass1_ctx_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    fmtAddr apAddr nlArgAddr nlTypeAddr fmtDq items

/-- Arbitrary-atom bundle Pass-2 (`f ≠ 0`) theorem for `printf_core`. -/
public theorem zig_printf_core_pass2_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaListCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr b.sn_write.id)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr b.printf_core.id) ctx
      (zigPrintfCorePass2Spec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq idx0 items mems acc) .sysv := by
  have hAddr : pl.atomAddr b.printf_core.id =
      (remapAtomPlacement b.idMap pl).atomAddr zigPrintfCoreAtom.id := by
    simp [remapAtomPlacement, bundle_idMap_printfCore]
  have hSwC : sc.snWriteAddr = (remapAtomPlacement b.idMap pl).atomAddr zigSnWriteAtom.id := by
    simpa [remapAtomPlacement, bundle_idMap_snWrite] using hSnWrite
  rw [hAddr]
  exact zig_printf_core_pass2_ctx_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen sc vc hSwC fmtAddr nlArgAddr nlTypeAddr fmtDq idx0 items mems acc

/-- Closed canonical `vfprintf` theorem over `ZigSnprintfPlacement` and `ZigSnprintfCtx`,
    parameterized only on external `memset`, `memcpy`, and `strnlen`. -/
public theorem zig_vfprintf_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaListCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr zigSnWriteAtom.id)
    (fmtAddr : BitVec 64) (fmtDq lockDq : Dfrac) (towriteDone : Bool) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "vfprintf") ctx
      (zigVfprintfSpec sc vc fmtAddr fmtDq lockDq towriteDone idx0 items mems acc) := by
  rw [hpl.sym_vfprintf]
  refine zig_vfprintf_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigVfprintfAtom.id)
    sc vc fmtAddr fmtDq lockDq towriteDone idx0 items mems acc
    (fun ap2 nlArg nlType =>
      zig_printf_core_pass1_ctx_ok hpl hctx fmtAddr ap2 nlArg nlType fmtDq items)
    (fun fBuf ap2 nlArg nlType =>
      zig_printf_core_pass2_ctx_ok hpl hctx hMemset hMemcpy hStrnlen
        { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 } hSnWrite
        fmtAddr nlArg nlType fmtDq idx0 items mems acc)
    (fun fBuf => by
      rw [hpl.sym_towrite]
      exact zig_towrite_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80 sc.bufCap sc.tail false acc)
    (fun fBuf => by
      have hSw := zig_sn_write_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigSnWriteAtom.id) hMemcpy
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 0#64 80
        sc.bufCap sc.tail .full (acc ++ fmtItemsBytes items (mems.map FmtArgMem.toArg)) []
      rwa [← hSnWrite] at hSw)

/-- Arbitrary-atom bundle `vfprintf` theorem at `pl.symAddr "vfprintf"`. -/
public theorem zig_vfprintf_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaListCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr b.sn_write.id)
    (fmtAddr : BitVec 64) (fmtDq lockDq : Dfrac) (towriteDone : Bool) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "vfprintf") ctx
      (zigVfprintfSpec sc vc fmtAddr fmtDq lockDq towriteDone idx0 items mems acc) := by
  have hSwC : sc.snWriteAddr = (remapAtomPlacement b.idMap pl).atomAddr zigSnWriteAtom.id := by
    simpa [remapAtomPlacement, bundle_idMap_snWrite] using hSnWrite
  exact zig_vfprintf_full_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen sc vc hSwC fmtAddr fmtDq lockDq towriteDone idx0 items mems acc

/-- Closed canonical `vsnprintf` theorem at `pl.symAddr "vsnprintf"`. -/
public theorem zig_vsnprintf_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems) := by
  rw [hpl.sym_vsnprintf]
  exact zig_vsnprintf_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigVsnprintfAtom.id)
    outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems hMemset
    (fun ab0 => zig_vfprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen _ _ rfl
      fmtAddr fmtDq .full false idx0 items mems [])

/-- Arbitrary-atom bundle `vsnprintf` theorem at `pl.symAddr "vsnprintf"`. -/
public theorem zig_vsnprintf_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems) :=
  zig_vsnprintf_full_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems

/-- Closed canonical `snprintf` theorem at `pl.symAddr "snprintf"`. -/
public theorem zig_snprintf_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) := by
  rw [hpl.sym_snprintf]
  exact zig_snprintf_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigSnprintfAtom.id)
    outBuf fmtAddr bufCap tail fmtDq stackSlots items mems
    (fun vc => zig_vsnprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq vc 0 items mems)

/-- Arbitrary-atom bundle `snprintf` theorem at `pl.symAddr "snprintf"`. -/
public theorem zig_snprintf_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) :=
  zig_snprintf_full_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq stackSlots items mems

/-! ## 3. `vsnprintfCoreSpec` (Exact Generalized Bounded-Buffer `vsnprintf`) -/

/-- Generalized bounded-buffer `vsnprintf` contract guaranteeing exact `out`, NUL-termination and
    truncation to `bufCap - 1` when `bufCap > 0`, zero writes when `bufCap = 0`, and exact return
    length `out.length < 2^31`. -/
@[expose] public def vsnprintfCoreSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigVsnprintfStackNeed
  pre := (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems).pre
  post := fun _ rb' =>
    let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length ∧ out.length < 2 ^ 31 ∧
      (bufCap > 0 → (snTruncate bufCap out).length ≤ bufCap ∧
        (snTruncate bufCap out).getLast? = some 0#8)⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
    vc.own idx0 ∗
    fmtArgsMem mems

@[simp] public theorem vsnprintfCoreSpec_frameX16 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    (vsnprintfCoreSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem vsnprintfCoreSpec_frameX30 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    (vsnprintfCoreSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_vsnprintf_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (vsnprintfCoreSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems) := by
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  refine abiCallOk_weaken_frame
    (zigVsnprintfSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems)
    (fun _ => ⌜out.length < 2 ^ 31⌝) (Nat.le_refl _)
    (zig_vsnprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems)
    (fun rb => by
      dsimp only [vsnprintfCoreSpec, zigVsnprintfSpec]
      refine pure_sepConj_elim_left fun h => ?_
      have hLt : out.length < 2 ^ 31 := h.2.2.2.2.2.1.2.2.2
      exact Entails.trans (pure_sepConj_intro_left hLt (pure_sepConj_intro_left h (Entails.refl _))) (by sep_perm))
    (fun _ rb' => by
      dsimp only [vsnprintfCoreSpec, zigVsnprintfSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗ ⌜out.length < 2 ^ 31⌝ ∗
        (SnOutPost outBuf bufCap tail out ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
         vc.own idx0 ∗ fmtArgsMem mems)) ?_
      refine pure_sepConj_elim_left fun hRet => pure_sepConj_elim_left fun hLt => ?_
      exact pure_sepConj_intro_left
        ⟨hRet, hLt, fun hPos => ⟨snTruncate_length_le bufCap out, snTruncate_last_nul hPos out⟩⟩
        (Entails.refl _))

public theorem zig_vsnprintf_core_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (vsnprintfCoreSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems) :=
  zig_vsnprintf_core_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq vc idx0 items mems

/-! ## 4. `cVsnprintfEbufBoundedSpec` (`RetErrorFmtKind` Bounded Error-Buffer `vsnprintf`) -/

private theorem safeInt_step (sp : FmtSpec) (pref : List (BitVec 8)) (k' : Nat)
    (tl : List (BitVec 8)) (items' : List FmtItem)
    (hSpBytes : sp.toBytes = pref)
    (hSpSyn : FmtSpecSyntaxValid sp)
    (hSpArg : sp.argCount = 1)
    (hSpMem : ∀ (v : BitVec 64) (rest : List FmtArgMem), FmtSpecMemValid sp (.int v :: rest))
    (hSpLen : ∀ (v : BitVec 64) (rest : List FmtArg), (fmtSpecConsume sp (.int v :: rest)).1.length ≤ 24)
    (hBytes : fmtItemsFmtBytes items' = tl)
    (hSyn : FmtItemsSyntaxValid items')
    (hCnt : fmtItemsArgCount items' ≤ k')
    (hMem : ∀ (vals : List (BitVec 64)), fmtItemsArgCount items' ≤ vals.length →
      let mems := (vals.take (fmtItemsArgCount items')).map FmtArgMem.int
      FmtItemsMemValid items' mems ∧
      (fmtItemsBytes items' (mems.map FmtArgMem.toArg)).length ≤ tl.length + 24 * k') :
    fmtItemsFmtBytes (.spec sp :: items') = pref ++ tl ∧
    FmtItemsSyntaxValid (.spec sp :: items') ∧
    fmtItemsArgCount (.spec sp :: items') ≤ k' + 1 ∧
    ∀ (vals : List (BitVec 64)), fmtItemsArgCount (.spec sp :: items') ≤ vals.length →
      let mems := (vals.take (fmtItemsArgCount (.spec sp :: items'))).map FmtArgMem.int
      FmtItemsMemValid (.spec sp :: items') mems ∧
      (fmtItemsBytes (.spec sp :: items') (mems.map FmtArgMem.toArg)).length ≤
        (pref ++ tl).length + 24 * (k' + 1) := by
  have hFmt : fmtItemsFmtBytes (.spec sp :: items') = pref ++ tl := by
    change sp.toBytes ++ fmtItemsFmtBytes items' = pref ++ tl; rw [hSpBytes, hBytes]
  have hSyn' : FmtItemsSyntaxValid (.spec sp :: items') := fun it hit => by
    simp only [List.mem_cons] at hit; rcases hit with rfl | htl
    · exact hSpSyn
    · exact hSyn it htl
  have hArgEq : fmtItemsArgCount (.spec sp :: items') = fmtItemsArgCount items' + 1 := by
    simp only [fmtItemsArgCount, FmtItem.argCount, hSpArg]; omega
  refine ⟨hFmt, hSyn', by omega, fun vals hV => ?_⟩
  cases vals with
  | nil => simp [hArgEq] at hV
  | cons v vs =>
    have hV' : fmtItemsArgCount items' ≤ vs.length := by simp [hArgEq] at hV; omega
    obtain ⟨hM', hL'⟩ := hMem vs hV'
    refine ⟨?_, ?_⟩
    · simp only [hArgEq, List.take_succ_cons, List.map_cons, FmtItemsMemValid, hSpArg,
        List.drop_succ_cons, List.drop_zero]
      exact ⟨hSpMem v _, hM'⟩
    · simp only [hArgEq, List.take_succ_cons, List.map_cons, fmtItemsBytes_spec, hSpArg,
        List.drop_succ_cons, List.drop_zero, List.length_append, FmtArgMem.toArg]
      have hDir := hSpLen v (List.map FmtArgMem.toArg (List.map FmtArgMem.int (List.take (fmtItemsArgCount items') vs)))
      have hL'' : (fmtItemsBytes items' (List.map FmtArgMem.toArg
          (List.map FmtArgMem.int (List.take (fmtItemsArgCount items') vs)))).length ≤
          tl.length + 24 * k' := hL'
      have hPref : (pref ++ tl).length = pref.length + tl.length := List.length_append
      omega

private theorem items_of_safeIntFmt : ∀ (k : Nat) (f : List (BitVec 8)),
    isSafeIntFmt k f = true →
    ∃ items : List FmtItem,
      fmtItemsFmtBytes items = f ∧
      FmtItemsSyntaxValid items ∧
      fmtItemsArgCount items ≤ k ∧
      ∀ (vals : List (BitVec 64)),
        fmtItemsArgCount items ≤ vals.length →
        let mems := (vals.take (fmtItemsArgCount items)).map FmtArgMem.int
        FmtItemsMemValid items mems ∧
        (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length ≤ f.length + 24 * k
  | _, [], _ =>
    ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _, fun _ _ => ⟨trivial, Nat.zero_le _⟩⟩
  | k, b :: rest, hfmt => by
    by_cases hp : b = 0x25#8
    · subst hp
      cases k with
      | zero => simp [isSafeIntFmt] at hfmt
      | succ k' =>
        cases rest with
        | nil => simp [isSafeIntFmt] at hfmt
        | cons c1 tl =>
          by_cases h1 : c1 = 0x64#8
          · subst h1
            obtain ⟨items', hB, hS, hC, hM⟩ := items_of_safeIntFmt k' tl hfmt
            exact ⟨.spec { conv := .d } :: items',
              safeInt_step { conv := .d } [0x25#8, 0x64#8] k' tl items' rfl (by simp [FmtSpecSyntaxValid]) rfl
                (fun _ _ => trivial)
                (fun v _ => by
                  simp only [fmtSpecConsume, show (FmtConv.d == FmtConv.percent) = false from rfl,
                    fmtDirectiveBytes, FmtArg.asInt64, fmtPadAssemble_length,
                    Option.isSome_none, Option.getD_none, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
                  let u := if (FmtLength.none.narrowSigned v).msb = true
                    then (-FmtLength.none.narrowSigned v).toNat
                    else (FmtLength.none.narrowSigned v).toNat
                  have h20 := fmtDecDigitsRaw_length_le u
                  change max 0 ((if (FmtLength.none.narrowSigned v).msb = true then [45#8] else []).length +
                    max (if u = 0 ∧ none = some 0 then 0 else max 0 ((fmtDecDigitsRaw u).length + if u = 0 then 1 else 0))
                      (fmtDecDigitsRaw u).length) ≤ 24
                  repeat first | split | (simp; omega))
                hB hS hC hM⟩
          · by_cases h2 : c1 = 0x63#8
            · subst h2
              obtain ⟨items', hB, hS, hC, hM⟩ := items_of_safeIntFmt k' tl hfmt
              exact ⟨.spec { conv := .c } :: items',
                safeInt_step { conv := .c } [0x25#8, 0x63#8] k' tl items' rfl (by simp [FmtSpecSyntaxValid]) rfl
                  (fun _ _ => trivial)
                  (fun v _ => by simp [fmtSpecConsume, fmtDirectiveBytes, fmtPadAssemble_length])
                  hB hS hC hM⟩
            · cases tl with
              | nil =>
                have hf : isSafeIntFmt (k' + 1) [0x25#8, c1] = false := by
                  unfold isSafeIntFmt; split <;> simp_all
                exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
              | cons c2 tl2 =>
                cases tl2 with
                | nil =>
                  have hf : isSafeIntFmt (k' + 1) [0x25#8, c1, c2] = false := by
                    unfold isSafeIntFmt; split <;> simp_all
                  exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
                | cons c3 tl3 =>
                  by_cases h3 : c1 = 0x30#8 ∧ c2 = 0x34#8 ∧ c3 = 0x78#8
                  · obtain ⟨rfl, rfl, rfl⟩ := h3
                    obtain ⟨items', hB, hS, hC, hM⟩ := items_of_safeIntFmt k' tl3 hfmt
                    let sp : FmtSpec := { flags := { zeroPad := true }, width := .fixed 4, conv := .x }
                    exact ⟨.spec sp :: items',
                      safeInt_step sp [0x25#8, 0x30#8, 0x34#8, 0x78#8] k' tl3 items' rfl
                        (by simp [sp, FmtSpecSyntaxValid]) rfl (fun _ _ => trivial)
                        (fun v rest => by
                          have h16 := fmtHexDigitsRaw_length_u64 true ((FmtLength.narrowUnsigned .none v).toNat)
                          have hEq : (fmtSpecConsume sp (.int v :: rest)).1 =
                              fmtDirectiveBytes { zeroPad := true } 4 none .none .x (.int v) := rfl
                          rw [hEq]
                          unfold fmtDirectiveBytes
                          dsimp only [FmtArg.asInt64]
                          rw [fmtPadAssemble_length]
                          by_cases h0 : FmtLength.none.narrowUnsigned v = 0#64 <;>
                            simp only [beq_self_eq_true, Option.getD_none,
                              Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                              Nat.zero_add, reduceCtorEq, and_false, h0] at h16 ⊢ <;> omega)
                        hB hS hC hM⟩
                  · have hf : isSafeIntFmt (k' + 1) (0x25#8 :: c1 :: c2 :: c3 :: tl3) = false := by
                      unfold isSafeIntFmt; split <;> simp_all
                    exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
    · have hstep : isSafeIntFmt k (b :: rest) = ((b != 0#8) && isSafeIntFmt k rest) := by
        conv => lhs; unfold isSafeIntFmt
        split <;> simp_all
      rw [hstep] at hfmt
      obtain ⟨hb0, hrest⟩ := Bool.and_eq_true_iff.mp hfmt
      have hNe0 : b ≠ 0#8 := by simpa using hb0
      obtain ⟨items', hB, hS, hC, hM⟩ := items_of_safeIntFmt k rest hrest
      refine ⟨.lit [b] :: items', ?_, ?_, by simpa [fmtItemsArgCount, FmtItem.argCount] using hC, ?_⟩
      · change [b] ++ fmtItemsFmtBytes items' = b :: rest; rw [hB]; rfl
      · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | htl
        · exact ⟨by simpa using Ne.symm hNe0, by simpa using Ne.symm hp⟩
        · exact hS it htl
      · intro vals hV
        obtain ⟨hM', hL'⟩ := hM vals (by simpa [fmtItemsArgCount, FmtItem.argCount] using hV)
        refine ⟨by simpa [FmtItemsMemValid, fmtItemsArgCount, FmtItem.argCount] using hM', ?_⟩
        simp only [fmtItemsBytes_lit, fmtItemsArgCount, FmtItem.argCount, Nat.zero_add,
          List.length_append, List.length_cons, List.length_nil]
        have hL'' : (fmtItemsBytes items' (List.map FmtArgMem.toArg
            (List.map FmtArgMem.int (List.take (fmtItemsArgCount items') vals)))).length ≤
            rest.length + 24 * k := hL'
        omega

private theorem items_of_safeOneStrFmt : ∀ (seen : Bool) (f : List (BitVec 8)),
    isSafeOneStrFmt seen f = true →
    ∃ items : List FmtItem,
      fmtItemsFmtBytes items = f ∧
      FmtItemsSyntaxValid items ∧
      (seen = true → fmtItemsArgCount items = 0 ∧
        FmtItemsMemValid items [] ∧
        (fmtItemsBytes items []).length = f.length) ∧
      (seen = false → fmtItemsArgCount items ≤ 1 ∧
        ∀ (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)),
          ptr ≠ 0#64 → 0#8 ∉ s → s.length < 2 ^ 31 →
          ptr.toNat + (s ++ 0#8 :: pad).length ≤ 2 ^ 64 →
          let mems : List FmtArgMem :=
            if fmtItemsArgCount items = 0 then [] else [.str ptr dq s (0#8 :: pad)]
          FmtItemsMemValid items mems ∧
          (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length ≤ f.length + s.length)
  | _, [], _ =>
    ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => ⟨rfl, trivial, rfl⟩,
      fun _ => ⟨Nat.zero_le _, fun _ _ _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩⟩⟩
  | seen, b :: rest, hfmt => by
    by_cases hp : b = 0x25#8
    · subst hp
      cases seen with
      | true => simp [isSafeOneStrFmt] at hfmt
      | false =>
        cases rest with
        | nil => simp [isSafeOneStrFmt] at hfmt
        | cons c1 tl =>
          by_cases hcs : c1 = 0x73#8
          · subst hcs
            obtain ⟨items', hB, hS, hT, _⟩ := items_of_safeOneStrFmt true tl hfmt
            obtain ⟨hCnt0, hMem0, hLen0⟩ := hT rfl
            refine ⟨.spec { conv := .s } :: items', ?_, ?_, fun h => Bool.false_ne_true h |>.elim, fun _ => ?_⟩
            · change [0x25#8, 0x73#8] ++ fmtItemsFmtBytes items' = 0x25#8 :: 0x73#8 :: tl; rw [hB]; rfl
            · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | htl
              · simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
              · exact hS it htl
            · have hArg1 : fmtItemsArgCount (.spec { conv := .s } :: items') = 1 := by
                simp [fmtItemsArgCount, FmtItem.argCount, FmtSpec.argCount, hCnt0]
              refine ⟨by omega, fun ptr dq s pad hPtr hNoNul hSLt hVa => ?_⟩
              simp only [hArg1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              refine ⟨⟨⟨hPtr, hNoNul, hVa, Or.inl ⟨hSLt, pad, rfl⟩⟩, hMem0⟩, ?_⟩
              simp only [fmtItemsBytes_spec, FmtSpec.argCount, List.map_cons, List.map_nil,
                List.drop_succ_cons, List.drop_zero, List.length_append, FmtArgMem.toArg, hLen0, List.length_cons]
              have hDir : (fmtSpecConsume { conv := .s } [.str s]).1.length = s.length := by
                simp [fmtSpecConsume, fmtDirectiveBytes, fmtPadAssemble_length]
              omega
          · have hf : isSafeOneStrFmt false (0x25#8 :: c1 :: tl) = false := by
              unfold isSafeOneStrFmt; split <;> simp_all
            exact absurd (hf.symm.trans hfmt) Bool.false_ne_true
    · have hstep : isSafeOneStrFmt seen (b :: rest) = ((b != 0#8) && isSafeOneStrFmt seen rest) := by
        conv => lhs; unfold isSafeOneStrFmt
        split <;> simp_all
      rw [hstep] at hfmt
      obtain ⟨hb0, hrest⟩ := Bool.and_eq_true_iff.mp hfmt
      have hNe0 : b ≠ 0#8 := by simpa using hb0
      obtain ⟨items', hB, hS, hT, hF⟩ := items_of_safeOneStrFmt seen rest hrest
      refine ⟨.lit [b] :: items', ?_, ?_, ?_, ?_⟩
      · change [b] ++ fmtItemsFmtBytes items' = b :: rest; rw [hB]; rfl
      · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | htl
        · exact ⟨by simpa using Ne.symm hNe0, by simpa using Ne.symm hp⟩
        · exact hS it htl
      · intro hs; obtain ⟨hCnt0, hMem0, hLen0⟩ := hT hs
        exact ⟨by simpa [fmtItemsArgCount, FmtItem.argCount] using hCnt0,
          by simpa [FmtItemsMemValid] using hMem0, by simp [fmtItemsBytes_lit, hLen0]⟩
      · intro hs; obtain ⟨hCnt1, hRestF⟩ := hF hs
        refine ⟨by simpa [fmtItemsArgCount, FmtItem.argCount] using hCnt1, fun ptr dq s pad hP hN hS hV => ?_⟩
        obtain ⟨hM, hL⟩ := hRestF ptr dq s pad hP hN hS hV
        simp only [fmtItemsArgCount, FmtItem.argCount, Nat.zero_add] at hM hL ⊢
        refine ⟨by simpa [FmtItemsMemValid] using hM, ?_⟩
        simp only [fmtItemsBytes_lit, List.length_append, List.length_cons, List.length_nil]
        have hL' : (fmtItemsBytes items' (List.map FmtArgMem.toArg
            (if fmtItemsArgCount items' = 0 then [] else [FmtArgMem.str ptr dq s (0#8 :: pad)]))).length ≤
            rest.length + s.length := hL
        omega

/-- Bounded error-buffer `vsnprintf` contract for `RetErrorFmtKind` (`isSafeIntFmt` /
    `isSafeOneStrFmt`), guaranteeing output stays strictly within `bufCap` and is NUL-terminated
    whenever `bufCap > 0`. -/
@[expose] public def cVsnprintfEbufBoundedSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (strPtr : BitVec 64) (strDq : Dfrac) (strPad : List (BitVec 8))
    (kind : RetErrorFmtKind) : AbiSpec where
  stackNeed := zigVsnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
      bufCap < 2 ^ 64 ∧ fmtAddr.toNat + kind.fmt.length + 1 ≤ 2 ^ 64 ∧ kind.isValid ∧
      (match kind with
       | .noPtrArgs _ => idx0 + 2 ≤ vc.allSlots.length
       | .oneStrArg _ s =>
         ∃ hIdx : idx0 < vc.allSlots.length,
           vc.allSlots[idx0]'hIdx = strPtr ∧ strPtr ≠ 0#64 ∧
           strPtr.toNat + (s ++ 0#8 :: strPad).length ≤ 2 ^ 64)⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (kind.fmt ++ [0#8]) ∗
    vc.own idx0 ∗
    (match kind with | .noPtrArgs _ => emp | .oneStrArg _ s => ptsTo strPtr strDq (s ++ 0#8 :: strPad))
  post := fun _ rb' =>
    ∃ₛ (out : List (BitVec 8)),
      ⌜rb'.x0 = BitVec.ofNat 64 out.length ∧ out.length < 2 ^ 31 ∧
        (bufCap > 0 → (snTruncate bufCap out).length ≤ bufCap ∧
          (snTruncate bufCap out).getLast? = some 0#8)⌝ ∗
      SnOutPost outBuf bufCap tail out ∗
      ptsTo fmtAddr fmtDq (kind.fmt ++ [0#8]) ∗
      vc.own idx0 ∗
      (match kind with | .noPtrArgs _ => emp | .oneStrArg _ s => ptsTo strPtr strDq (s ++ 0#8 :: strPad))

@[simp] public theorem cVsnprintfEbufBoundedSpec_frameX16 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (strPtr : BitVec 64) (strDq : Dfrac) (strPad : List (BitVec 8)) (kind : RetErrorFmtKind) :
    (cVsnprintfEbufBoundedSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 strPtr strDq strPad kind).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem cVsnprintfEbufBoundedSpec_frameX30 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (strPtr : BitVec 64) (strDq : Dfrac) (strPad : List (BitVec 8)) (kind : RetErrorFmtKind) :
    (cVsnprintfEbufBoundedSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 strPtr strDq strPad kind).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_vsnprintf_ebuf_bounded_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (strPtr : BitVec 64) (strDq : Dfrac) (strPad : List (BitVec 8))
    (kind : RetErrorFmtKind) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (cVsnprintfEbufBoundedSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 strPtr strDq strPad kind) := by
  refine abiCallOk_weaken_ex (α := List FmtItem × List FmtArgMem)
    (fun p => vsnprintfCoreSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 p.1 p.2)
    (fun _ => Nat.le_refl _)
    (fun p => zig_vsnprintf_core_ok hpl hctx hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq vc idx0 p.1 p.2) ?_
  intro rb
  dsimp only [cVsnprintfEbufBoundedSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hCap, hFmtVa, hKindValid, hArgOk⟩ => ?_
  cases kind with
  | noPtrArgs fmt =>
    dsimp only [RetErrorFmtKind.fmt, RetErrorFmtKind.isValid] at hFmtVa hKindValid ⊢
    obtain ⟨_, hSafe, hFmtLen⟩ := hKindValid
    obtain ⟨items, hBytes, hSyn, hCnt, hMemFn⟩ := items_of_safeIntFmt 2 fmt hSafe
    let vals := vc.allSlots.drop idx0
    have hValsLen : fmtItemsArgCount items ≤ vals.length := by
      simp only [vals, List.length_drop]; omega
    let mems := (vals.take (fmtItemsArgCount items)).map FmtArgMem.int
    obtain ⟨hMemV, hOutLe⟩ := hMemFn vals hValsLen
    have hMemsLen : mems.length = fmtItemsArgCount items := by simp [mems]; omega
    have hVaMatch : VaSlotsMatch vc idx0 mems := by
      refine ⟨by omega, fun k hk => ?_⟩
      simp only [mems, vals, List.getElem_map, List.getElem_take, List.getElem_drop, FmtArgMem.rawVal]
    have hFmtZ : fmtItemsFmtBytesZ items = fmt ++ [0#8] := by simp [fmtItemsFmtBytesZ, hBytes]
    have hFmtArgsEmp : fmtArgsMem mems = emp := by
      have hAllInt : ∀ (xs : List (BitVec 64)), fmtArgsMem (xs.map FmtArgMem.int) = emp := by
        intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [fmtArgsMem, FmtArgMem.mem, ih]
      exact hAllInt _
    have hOutLt : (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length < 2 ^ 31 := by
      have h1 : (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length ≤ fmt.length + 24 * 2 := hOutLe
      omega
    have hValid : FmtItemsValid items mems := ⟨hSyn, hMemV, hMemsLen, hOutLt⟩
    refine Entails.trans ?_ (sepExists_intro _ (items, mems))
    dsimp only [vsnprintfCoreSpec, zigVsnprintfSpec]
    rw [hFmtZ, hFmtArgsEmp]
    have hPure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
        bufCap < 2 ^ 64 ∧ FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
        fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31 :=
      ⟨hx0, hx1, hx2, hx3, hCap, hValid, hVaMatch,
        by simp only [List.length_append, List.length_singleton]; omega, by rw [hBytes]; omega⟩
    refine Entails.trans (pure_sepConj_intro_left hPure (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
         bufCap < 2 ^ 64 ∧ FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
         fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
       SnOutPre outBuf bufCap tail ∗ ptsTo fmtAddr fmtDq (fmt ++ [0#8]) ∗ vc.own idx0 ∗ emp) ∗ emp) ?_
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
    exact Entails.trans (by sep_perm) (sepExists_intro _ (fmtItemsBytes items (mems.map FmtArgMem.toArg)))
  | oneStrArg fmt s =>
    dsimp only [RetErrorFmtKind.fmt, RetErrorFmtKind.isValid] at hFmtVa hKindValid ⊢
    obtain ⟨_, hSafe, hFmtLen, hNoNul, hSLen⟩ := hKindValid
    obtain ⟨hIdxLt, hSlotEq, hPtrNe, hStrVa⟩ := hArgOk
    obtain ⟨items, hBytes, hSyn, _, hFalse⟩ := items_of_safeOneStrFmt false fmt hSafe
    obtain ⟨hCnt1, hMemFn⟩ := hFalse rfl
    obtain ⟨hMemV, hOutLe⟩ := hMemFn strPtr strDq s strPad hPtrNe hNoNul (by omega) hStrVa
    let mems : List FmtArgMem :=
      if fmtItemsArgCount items = 0 then [] else [.str strPtr strDq s (0#8 :: strPad)]
    have hMemsLen : mems.length = fmtItemsArgCount items := by
      dsimp only [mems]; split <;> simp <;> omega
    have hVaMatch : VaSlotsMatch vc idx0 mems := by
      dsimp only [mems]
      split
      · exact ⟨by simp; omega, fun _ hk => by simp at hk⟩
      · refine ⟨by simp; omega, fun k hk => ?_⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa [FmtArgMem.rawVal] using hSlotEq
    have hFmtZ : fmtItemsFmtBytesZ items = fmt ++ [0#8] := by simp [fmtItemsFmtBytesZ, hBytes]
    have hOutLt : (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length < 2 ^ 31 := by
      have h1 : (fmtItemsBytes items (mems.map FmtArgMem.toArg)).length ≤ fmt.length + s.length := hOutLe
      omega
    have hValid : FmtItemsValid items mems := ⟨hSyn, hMemV, hMemsLen, hOutLt⟩
    refine Entails.trans ?_ (sepExists_intro _ (items, mems))
    dsimp only [vsnprintfCoreSpec, zigVsnprintfSpec]
    rw [hFmtZ]
    by_cases hC0 : fmtItemsArgCount items = 0
    · have hMemsNil : mems = [] := by simp [mems, hC0]
      rw [hMemsNil] at hValid hVaMatch ⊢; dsimp only [fmtArgsMem]
      have hPure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsValid items [] ∧ VaSlotsMatch vc idx0 [] ∧
          fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hx3, hCap, hValid, hVaMatch,
          by simp only [List.length_append, List.length_singleton]; omega, by rw [hBytes]; omega⟩
      refine Entails.trans (pure_sepConj_intro_left hPure (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
           bufCap < 2 ^ 64 ∧ FmtItemsValid items [] ∧ VaSlotsMatch vc idx0 [] ∧
           fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
         SnOutPre outBuf bufCap tail ∗ ptsTo fmtAddr fmtDq (fmt ++ [0#8]) ∗ vc.own idx0 ∗ emp) ∗
        ptsTo strPtr strDq (s ++ 0#8 :: strPad)) ?_
      refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
      exact Entails.trans (by sep_perm) (sepExists_intro _ (fmtItemsBytes items []))
    · have hMemsOne : mems = [.str strPtr strDq s (0#8 :: strPad)] := by simp [mems, hC0]
      rw [hMemsOne] at hValid hVaMatch ⊢; dsimp only [fmtArgsMem, FmtArgMem.mem]
      have hPure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsValid items [.str strPtr strDq s (0#8 :: strPad)] ∧
          VaSlotsMatch vc idx0 [.str strPtr strDq s (0#8 :: strPad)] ∧
          fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hx3, hCap, hValid, hVaMatch,
          by simp only [List.length_append, List.length_singleton]; omega, by rw [hBytes]; omega⟩
      refine Entails.trans (pure_sepConj_intro_left hPure (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = vc.apAddr ∧
           bufCap < 2 ^ 64 ∧ FmtItemsValid items [.str strPtr strDq s (0#8 :: strPad)] ∧
           VaSlotsMatch vc idx0 [.str strPtr strDq s (0#8 :: strPad)] ∧
           fmtAddr.toNat + (fmt ++ [0#8]).length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
         SnOutPre outBuf bufCap tail ∗ ptsTo fmtAddr fmtDq (fmt ++ [0#8]) ∗ vc.own idx0 ∗
         (ptsTo strPtr strDq (s ++ 0#8 :: strPad) ∗ emp)) ∗ emp) ?_
      refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
      exact Entails.trans (by sep_perm)
        (sepExists_intro _ (fmtItemsBytes items (([FmtArgMem.str strPtr strDq s (0#8 :: strPad)]).map FmtArgMem.toArg)))

public theorem zig_vsnprintf_ebuf_bounded_bundle_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaListCfg) (idx0 : Nat)
    (strPtr : BitVec 64) (strDq : Dfrac) (strPad : List (BitVec 8))
    (kind : RetErrorFmtKind) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (cVsnprintfEbufBoundedSpec outBuf fmtAddr bufCap tail fmtDq vc idx0 strPtr strDq strPad kind) :=
  zig_vsnprintf_ebuf_bounded_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq vc idx0 strPtr strDq strPad kind

/-! ## 5. `snprintfTokensSpec` (`FmtToken`-List `snprintf`) -/

/-- Convenience `FmtToken`-list `snprintf` contract covering `.lit`, `.specD`, `.specC`,
    `.spec04x`, `.specS`, and general `.spec s` via `fmtTokensToItems`. -/
@[expose] public def snprintfTokensSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (toks : List FmtToken) (mems : List FmtArgMem) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      bufCap < 2 ^ 64 ∧
      FmtItemsValid (fmtTokensToItems toks) mems ∧
      SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 stackSlots mems ∧
      fmtAddr.toNat + (fmtTokensBytes toks ++ [0#8]).length ≤ 2 ^ 64 ∧
      (fmtTokensBytes toks).length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (fmtTokensBytes toks ++ [0#8]) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems
  post := fun rb rb' =>
    let out := fmtItemsBytes (fmtTokensToItems toks) (mems.map FmtArgMem.toArg)
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (fmtTokensBytes toks ++ [0#8]) ∗
    ptsToU64List rb.sp .full stackSlots ∗
    fmtArgsMem mems

@[simp] public theorem snprintfTokensSpec_frameX16 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (toks : List FmtToken) (mems : List FmtArgMem) :
    (snprintfTokensSpec outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem snprintfTokensSpec_frameX30 (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (toks : List FmtToken) (mems : List FmtArgMem) :
    (snprintfTokensSpec outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_snprintf_tokens_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (toks : List FmtToken) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfTokensSpec outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems) := by
  have hEq : snprintfTokensSpec outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems =
      zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq stackSlots (fmtTokensToItems toks) mems := by
    unfold snprintfTokensSpec zigSnprintfSpec
    simp only [fmtItemsFmtBytesZ, fmtItemsFmtBytes_of_tokens]
  rw [hEq]
  exact zig_snprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen
    outBuf fmtAddr bufCap tail fmtDq stackSlots (fmtTokensToItems toks) mems

public theorem zig_snprintf_tokens_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (toks : List FmtToken) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfTokensSpec outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems) :=
  zig_snprintf_tokens_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq stackSlots toks mems

/-! ## 6. `snprintfStrSpec` & `snprintfPrecStrSpec` (`"%s"` and `"%.*s"`) -/

/-- Convenience `"%s"` string-copy / truncation `snprintf` contract. -/
@[expose] public def snprintfStrSpec (outBuf fmtAddr strPtr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac)
    (s strPad : List (BitVec 8)) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ rb.x3 = strPtr ∧
      bufCap < 2 ^ 64 ∧ fmtAddr.toNat + 3 ≤ 2 ^ 64 ∧
      strPtr ≠ 0#64 ∧ 0#8 ∉ s ∧ s.length < 2 ^ 31 ∧
      strPtr.toNat + (s ++ 0#8 :: strPad).length ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x73#8, 0#8] ∗
    ptsTo strPtr strDq (s ++ 0#8 :: strPad)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗
    SnOutPost outBuf bufCap tail s ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x73#8, 0#8] ∗
    ptsTo strPtr strDq (s ++ 0#8 :: strPad)

@[simp] public theorem snprintfStrSpec_frameX16 (outBuf fmtAddr strPtr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac) (s strPad : List (BitVec 8)) :
    (snprintfStrSpec outBuf fmtAddr strPtr bufCap tail fmtDq strDq s strPad).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem snprintfStrSpec_frameX30 (outBuf fmtAddr strPtr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac) (s strPad : List (BitVec 8)) :
    (snprintfStrSpec outBuf fmtAddr strPtr bufCap tail fmtDq strDq s strPad).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_snprintf_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr strPtr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq strDq : Dfrac) (s strPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfStrSpec outBuf fmtAddr strPtr bufCap tail fmtDq strDq s strPad) := by
  let items : List FmtItem := [.spec { conv := .s }]
  let mems : List FmtArgMem := [.str strPtr strDq s (0#8 :: strPad)]
  have hFmt : fmtItemsFmtBytesZ items = [0x25#8, 0x73#8, 0#8] := rfl
  have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) = s := by
    simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, fmtPadAssemble, FmtArgMem.toArg]
  refine abiCallOk_weaken_frame
    (zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq [] items mems) (fun _ => emp) (Nat.le_refl _)
    (zig_snprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun rb => by
      dsimp only [snprintfStrSpec, zigSnprintfSpec, ptsToU64List, mems, fmtArgsMem, FmtArgMem.mem]
      rw [hFmt]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hCap, hFmtVa, hPtr, hNoNul, hSLt, hStrVa⟩ => ?_
      have hValid : FmtItemsValid items mems := by
        refine ⟨fun it hit => by simp [items] at hit; subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid],
          ⟨⟨hPtr, hNoNul, hStrVa, Or.inl ⟨hSLt, strPad, rfl⟩⟩, trivial⟩, rfl, by rw [hOut]; exact hSLt⟩
      have hArgs : SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] mems :=
        ⟨by simp [mems], fun k hk => by
          have hk0 : k = 0 := by simp [mems] at hk; omega
          subst hk0; simpa [mems, FmtArgMem.rawVal] using hx3⟩
      have hPure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsValid items mems ∧
          SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] mems ∧
          fmtAddr.toNat + ([0x25#8, 0x73#8, 0#8] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
      exact Entails.trans (pure_sepConj_intro_left hPure (Entails.refl _)) (by sep_perm))
    (fun _ rb' => by
      dsimp only [snprintfStrSpec, zigSnprintfSpec, ptsToU64List, mems, fmtArgsMem, FmtArgMem.mem]
      rw [hFmt]
      have hOut' : fmtItemsBytes items (List.map FmtArgMem.toArg [FmtArgMem.str strPtr strDq s (0#8 :: strPad)]) = s := hOut
      rw [hOut']; sep_perm)

public theorem zig_snprintf_str_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr strPtr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq strDq : Dfrac) (s strPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfStrSpec outBuf fmtAddr strPtr bufCap tail fmtDq strDq s strPad) :=
  zig_snprintf_str_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr strPtr bufCap tail fmtDq strDq s strPad

/-- Convenience `"%.*s"` bounded string-copy / truncation `snprintf` contract (no NUL terminator
    required in `s` when `prec ≤ s.length`). -/
@[expose] public def snprintfPrecStrSpec (outBuf fmtAddr strPtr : BitVec 64) (bufCap prec : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac)
    (s strTail : List (BitVec 8)) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.x3 = BitVec.ofNat 64 prec ∧ rb.x4 = strPtr ∧
      bufCap < 2 ^ 64 ∧ prec < 2 ^ 31 ∧ prec ≤ s.length ∧
      fmtAddr.toNat + 5 ≤ 2 ^ 64 ∧
      strPtr ≠ 0#64 ∧ 0#8 ∉ s ∧ strPtr.toNat + (s ++ strTail).length ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x73#8, 0#8] ∗
    ptsTo strPtr strDq (s ++ strTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 (s.take prec).length⌝ ∗
    SnOutPost outBuf bufCap tail (s.take prec) ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x73#8, 0#8] ∗
    ptsTo strPtr strDq (s ++ strTail)

@[simp] public theorem snprintfPrecStrSpec_frameX16 (outBuf fmtAddr strPtr : BitVec 64)
    (bufCap prec : Nat) (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac)
    (s strTail : List (BitVec 8)) :
    (snprintfPrecStrSpec outBuf fmtAddr strPtr bufCap prec tail fmtDq strDq s strTail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem snprintfPrecStrSpec_frameX30 (outBuf fmtAddr strPtr : BitVec 64)
    (bufCap prec : Nat) (tail : Option (List (BitVec 8))) (fmtDq strDq : Dfrac)
    (s strTail : List (BitVec 8)) :
    (snprintfPrecStrSpec outBuf fmtAddr strPtr bufCap prec tail fmtDq strDq s strTail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_snprintf_prec_str_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr strPtr : BitVec 64) (bufCap prec : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq strDq : Dfrac) (s strTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfPrecStrSpec outBuf fmtAddr strPtr bufCap prec tail fmtDq strDq s strTail) := by
  let items : List FmtItem := [.spec { prec := .star, conv := .s }]
  let mems : List FmtArgMem := [.int (BitVec.ofNat 64 prec), .str strPtr strDq s strTail]
  have hFmt : fmtItemsFmtBytesZ items = [0x25#8, 0x2e#8, 0x2a#8, 0x73#8, 0#8] := rfl
  refine abiCallOk_weaken_frame
    (zigSnprintfSpec outBuf fmtAddr bufCap tail fmtDq [] items mems) (fun _ => ⌜prec < 2 ^ 31⌝) (Nat.le_refl _)
    (zig_snprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun rb => by
      dsimp only [snprintfPrecStrSpec, zigSnprintfSpec, ptsToU64List, mems, fmtArgsMem, FmtArgMem.mem]
      rw [hFmt]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hCap, hPrecLt, hPrecLe, hFmtVa, hPtr, hNoNul, hStrVa⟩ => ?_
      have hTr : (BitVec.ofNat 64 prec).truncate 32 = BitVec.ofNat 32 prec := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : prec < 2 ^ 32)]
      have hMsb : ((BitVec.ofNat 64 prec).truncate 32).msb = false := by
        rw [hTr, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
      have hToNat : ((BitVec.ofNat 64 prec).truncate 32).toNat = prec := by
        rw [hTr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hToInt : (BitVec.ofNat 32 prec).toInt = (prec : Int) := by
        unfold BitVec.toInt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prec < 2 ^ 32)]
        simp [show ¬ (2 ^ 32 ≤ 2 * prec) by omega]
      have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) = s.take prec := by
        simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, fmtPadAssemble,
          FmtArgMem.toArg, FmtArg.asInt64, hTr, hToInt, show ¬ ((prec : Int) < 0) by omega]
      have hValid : FmtItemsValid items mems := by
        refine ⟨fun it hit => by simp [items] at hit; subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid],
          ⟨by dsimp only [mems]
              simp only [FmtSpecMemValid, FmtSpecPrecMemValid, FmtConvValValid, hMsb, hToNat, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hPtr, hNoNul, hStrVa, Or.inr ⟨prec, rfl, hPrecLe, hPrecLt⟩⟩, trivial⟩,
          rfl, by rw [hOut]; simp; omega⟩
      have hArgs : SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] mems :=
        ⟨by simp [mems], fun k hk => by
          have hk2 : k = 0 ∨ k = 1 := by simp [mems] at hk; omega
          rcases hk2 with rfl | rfl <;> simpa [mems, FmtArgMem.rawVal] using (by first | exact hx3 | exact hx4)⟩
      have hPure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsValid items mems ∧
          SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] mems ∧
          fmtAddr.toNat + ([0x25#8, 0x2e#8, 0x2a#8, 0x73#8, 0#8] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
      exact Entails.trans (pure_sepConj_intro_left hPrecLt (pure_sepConj_intro_left hPure (Entails.refl _))) (by sep_perm))
    (fun _ rb' => by
      dsimp only [snprintfPrecStrSpec, zigSnprintfSpec, ptsToU64List, mems, fmtArgsMem, FmtArgMem.mem]
      rw [hFmt]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜prec < 2 ^ 31⌝ ∗
        (⌜rb'.x0 = BitVec.ofNat 64 (fmtItemsBytes items (List.map FmtArgMem.toArg mems)).length⌝ ∗
         SnOutPost outBuf bufCap tail (fmtItemsBytes items (List.map FmtArgMem.toArg mems)) ∗
         ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x73#8, 0#8] ∗ emp ∗
         (emp ∗ ptsTo strPtr strDq (s ++ strTail) ∗ emp))) ?_
      refine pure_sepConj_elim_left fun hPLt => ?_
      have hTr : (BitVec.ofNat 64 prec).truncate 32 = BitVec.ofNat 32 prec := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : prec < 2 ^ 32)]
      have hToInt : (BitVec.ofNat 32 prec).toInt = (prec : Int) := by
        unfold BitVec.toInt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prec < 2 ^ 32)]
        simp [show ¬ (2 ^ 32 ≤ 2 * prec) by omega]
      have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) = s.take prec := by
        simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, fmtPadAssemble,
          FmtArgMem.toArg, FmtArg.asInt64, hTr, hToInt, show ¬ ((prec : Int) < 0) by omega]
      have hOut' : fmtItemsBytes items (List.map FmtArgMem.toArg
          [FmtArgMem.int (BitVec.ofNat 64 prec), FmtArgMem.str strPtr strDq s strTail]) = s.take prec := hOut
      rw [hOut']; sep_perm)

public theorem zig_snprintf_prec_str_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr strPtr : BitVec 64) (bufCap prec : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq strDq : Dfrac) (s strTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (snprintfPrecStrSpec outBuf fmtAddr strPtr bufCap prec tail fmtDq strDq s strTail) :=
  zig_snprintf_prec_str_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen outBuf fmtAddr strPtr bufCap prec tail fmtDq strDq s strTail

/-! ## 7. `zigSnprintfOlStartSpec` (`"<ol start=\"%d\""`) & `zigSnprintfU04XSpec` (`"<U+%.4X>"`) -/

/-- Exact `"<ol start=\"%d\""` `snprintf` contract for `0 ≤ start < 2^31` into an uninitialized
    buffer of capacity `bufCap` (`(olStartBytes start).length + 1 ≤ bufCap < 2^64`). -/
@[expose] public def zigSnprintfOlStartSpec (bufPtr fmtPtr : BitVec 64) (bufCap start : Nat)
    (fmtDq : Dfrac := .discarded) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    let outBs := olStartBytes start
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 start ∧ start < 2 ^ 31 ∧
      outBs.length + 1 ≤ bufCap ∧ bufCap < 2 ^ 64 ∧
      bufPtr.toNat + bufCap ≤ 2 ^ 64 ∧ fmtPtr.toNat + olStartFmtBytes.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr bufCap ∗
    ptsTo fmtPtr fmtDq olStartFmtBytes
  post := fun _ rb' =>
    let outBs := olStartBytes start
    ⌜rb'.x0 = BitVec.ofNat 64 outBs.length⌝ ∗
    ptsTo bufPtr .full (outBs ++ [0#8]) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (outBs.length + 1)) (bufCap - (outBs.length + 1)) ∗
    ptsTo fmtPtr fmtDq olStartFmtBytes

@[simp] public theorem zigSnprintfOlStartSpec_frameX16 (bufPtr fmtPtr : BitVec 64)
    (bufCap start : Nat) (fmtDq : Dfrac := .discarded) :
    (zigSnprintfOlStartSpec bufPtr fmtPtr bufCap start fmtDq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem zigSnprintfOlStartSpec_frameX30 (bufPtr fmtPtr : BitVec 64)
    (bufCap start : Nat) (fmtDq : Dfrac := .discarded) :
    (zigSnprintfOlStartSpec bufPtr fmtPtr bufCap start fmtDq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_snprintf_ol_start_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (bufPtr fmtPtr : BitVec 64) (bufCap start : Nat) (fmtDq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfOlStartSpec bufPtr fmtPtr bufCap start fmtDq) := by
  refine abiCallOk_weaken_ex (α := BitVec 64)
    (fun x3 => zigSnprintfSpec bufPtr fmtPtr bufCap none fmtDq [] olStartItems [.int x3])
    (fun _ => Nat.le_refl _)
    (fun x3 => zig_snprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen
      bufPtr fmtPtr bufCap none fmtDq [] olStartItems [.int x3]) ?_
  intro rb
  dsimp only [zigSnprintfOlStartSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hStartLt, hFit, hCap, hBufVa, hFmtVa⟩ => ?_
  have hNarrow : FmtLength.narrowSigned .none rb.x3 = FmtLength.narrowSigned .none (BitVec.ofNat 64 start) := by
    simp only [FmtLength.narrowSigned, hx3]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : start < 2 ^ 32)]
  have hOut : fmtItemsBytes olStartItems [FmtArgMem.toArg (.int rb.x3)] = olStartBytes start := by
    rw [← fmtItemsBytes_olStart hStartLt]
    have hD : fmtDirectiveBytes {} 0 none .none .d (.int rb.x3) =
        fmtDirectiveBytes {} 0 none .none .d (.int (BitVec.ofNat 64 start)) := by
      unfold fmtDirectiveBytes; dsimp only [FmtArg.asInt64]; rw [hNarrow]
    simpa only [olStartItems, fmtItemsBytes, fmtSpecConsume,
      show (FmtConv.d == FmtConv.percent) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      FmtArgMem.toArg, FmtArg.ofNat, List.headD_cons, List.append_nil] using
      congrArg (fun mid => olStartPrefixBytes ++ (mid ++ [0x22#8])) hD
  have hOutLen : (olStartBytes start).length < 2 ^ 31 := by
    unfold olStartBytes
    have h10 := (natDecBytes_length_u32 (by omega : start < 2 ^ 32)).2
    simp [olStartPrefixBytes]; omega
  have hValid : FmtItemsValid olStartItems [.int rb.x3] := by
    refine ⟨?_, ⟨trivial, trivial⟩, rfl, by simpa [hOut] using hOutLen⟩
    intro it hit
    simp only [olStartItems, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> simp [FmtItemSyntaxValid, FmtSpecSyntaxValid, olStartPrefixBytes]
  have hArgs : SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] :=
    ⟨by simp, fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; rfl⟩
  have hCapNe : bufCap ≠ 0 := by omega
  refine Entails.trans ?_ (sepExists_intro _ rb.x3)
  dsimp only [zigSnprintfSpec, SnOutPre, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
  simp only [olStartItems_fmtBytes, hCapNe, ↓reduceIte]
  have hPure1 : rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtPtr ∧ bufCap < 2 ^ 64 ∧
      FmtItemsValid olStartItems [.int rb.x3] ∧
      SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] ∧
      fmtPtr.toNat + olStartFmtBytes.length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes olStartItems).length < 2 ^ 31 :=
    ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
  have hPure2 : bufCap < 2 ^ 64 ∧ bufPtr.toNat + bufCap ≤ 2 ^ 64 := ⟨hCap, hBufVa⟩
  refine Entails.trans (pure_sepConj_intro_left hPure1 (pure_sepConj_intro_left hPure2 (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtPtr ∧ bufCap < 2 ^ 64 ∧
       FmtItemsValid olStartItems [.int rb.x3] ∧
       SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] ∧
       fmtPtr.toNat + olStartFmtBytes.length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes olStartItems).length < 2 ^ 31⌝ ∗
     (⌜bufCap < 2 ^ 64 ∧ bufPtr.toNat + bufCap ≤ 2 ^ 64⌝ ∗ ptsToUninit bufPtr bufCap) ∗
     ptsTo fmtPtr fmtDq olStartFmtBytes ∗ emp ∗ (emp ∗ emp)) ∗ emp) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
  dsimp only [SnOutPost, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
  simp only [hCapNe, ↓reduceIte, List.map_cons, List.map_nil, hOut, snTruncate_of_fit hFit,
    List.length_append, List.length_singleton]
  sep_perm

public theorem zig_snprintf_ol_start_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (bufPtr fmtPtr : BitVec 64) (bufCap start : Nat) (fmtDq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfOlStartSpec bufPtr fmtPtr bufCap start fmtDq) :=
  zig_snprintf_ol_start_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen bufPtr fmtPtr bufCap start fmtDq

/-- Exact `"<U+%.4X>"` `snprintf(buf, 9, "<U+%.4X>", c)` contract for Zig 0.17.1 (`c ≤ 0x1F`). -/
@[expose] public def zigSnprintfU04XSpec (bufPtr fmtPtr : BitVec 64) (fmtDq : Dfrac)
    (c : BitVec 32) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 9#64 ∧ rb.x2 = fmtPtr ∧
      rb.x3.truncate 32 = c ∧ c.toNat ≤ 0x1F ∧
      bufPtr.toNat + 9 ≤ 2 ^ 64 ∧ fmtPtr.toNat + u04XFmtBytes.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr 9 ∗
    ptsTo fmtPtr fmtDq u04XFmtBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 8#64⌝ ∗
    ptsTo bufPtr .full (u04XBodyBytes c ++ [0#8]) ∗
    ptsTo fmtPtr fmtDq u04XFmtBytes

@[simp] public theorem zigSnprintfU04XSpec_frameX16 (bufPtr fmtPtr : BitVec 64) (fmtDq : Dfrac)
    (c : BitVec 32) : (zigSnprintfU04XSpec bufPtr fmtPtr fmtDq c).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] public theorem zigSnprintfU04XSpec_frameX30 (bufPtr fmtPtr : BitVec 64) (fmtDq : Dfrac)
    (c : BitVec 32) : (zigSnprintfU04XSpec bufPtr fmtPtr fmtDq c).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem zig_snprintf_u04X_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl) (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (bufPtr fmtPtr : BitVec 64) (fmtDq : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx (zigSnprintfU04XSpec bufPtr fmtPtr fmtDq c) := by
  refine abiCallOk_weaken_ex (α := BitVec 64)
    (fun x3 => zigSnprintfSpec bufPtr fmtPtr 9 none fmtDq [] u04XItems [.int x3])
    (fun _ => Nat.le_refl _)
    (fun x3 => zig_snprintf_full_ok hpl hctx hMemset hMemcpy hStrnlen
      bufPtr fmtPtr 9 none fmtDq [] u04XItems [.int x3]) ?_
  intro rb
  dsimp only [zigSnprintfU04XSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hcLe, hBufVa, hFmtVa⟩ => ?_
  have hNarrow : FmtLength.narrowUnsigned .none rb.x3 = FmtLength.narrowUnsigned .none (c.zeroExtend 64) := by
    simp only [FmtLength.narrowUnsigned, hx3]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, 
      ]
  have hOut : fmtItemsBytes u04XItems [FmtArgMem.toArg (.int rb.x3)] = u04XBodyBytes c := by
    rw [← fmtItemsBytes_u04X c hcLe]
    have hX : fmtDirectiveBytes {} 0 (some 4) .none .X (.int rb.x3) =
        fmtDirectiveBytes {} 0 (some 4) .none .X (.int (c.zeroExtend 64)) := by
      unfold fmtDirectiveBytes; dsimp only [FmtArg.asInt64]; rw [hNarrow]
    simpa only [u04XItems, fmtItemsBytes, fmtSpecConsume,
      show (FmtConv.X == FmtConv.percent) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      FmtArgMem.toArg, FmtArg.ofUInt32, List.headD_cons, List.append_nil] using
      congrArg (fun mid => [0x3c#8, 0x55#8, 0x2b#8] ++ (mid ++ [0x3e#8])) hX
  have hBodyLen : (u04XBodyBytes c).length = 8 := by
    have hcEq : c = BitVec.ofNat 32 c.toNat := by simp
    rw [hcEq]; generalize c.toNat = n at hcLe
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
    | n + 32 => omega
  have hValid : FmtItemsValid u04XItems [.int rb.x3] := by
    refine ⟨?_, ⟨trivial, trivial⟩, rfl, by rw [List.map_cons, List.map_nil, hOut, hBodyLen]; decide⟩
    intro it hit
    simp only [u04XItems, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
  have hArgs : SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] :=
    ⟨by simp, fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; rfl⟩
  refine Entails.trans ?_ (sepExists_intro _ rb.x3)
  dsimp only [zigSnprintfSpec, SnOutPre, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
  rw [u04XItems_fmtBytes]
  have hPure1 : rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 9 ∧ rb.x2 = fmtPtr ∧ 9 < 2 ^ 64 ∧
      FmtItemsValid u04XItems [.int rb.x3] ∧
      SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] ∧
      fmtPtr.toNat + u04XFmtBytes.length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes u04XItems).length < 2 ^ 31 :=
    ⟨hx0, hx1, hx2, by decide, hValid, hArgs, hFmtVa, by decide⟩
  have hPure2 : 9 < 2 ^ 64 ∧ bufPtr.toNat + 9 ≤ 2 ^ 64 := ⟨by decide, hBufVa⟩
  refine Entails.trans (pure_sepConj_intro_left hPure1 (pure_sepConj_intro_left hPure2 (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 9 ∧ rb.x2 = fmtPtr ∧ 9 < 2 ^ 64 ∧
       FmtItemsValid u04XItems [.int rb.x3] ∧
       SnprintfArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 [] [.int rb.x3] ∧
       fmtPtr.toNat + u04XFmtBytes.length ≤ 2 ^ 64 ∧ (fmtItemsFmtBytes u04XItems).length < 2 ^ 31⌝ ∗
     (⌜9 < 2 ^ 64 ∧ bufPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗ ptsToUninit bufPtr 9) ∗
     ptsTo fmtPtr fmtDq u04XFmtBytes ∗ emp ∗ (emp ∗ emp)) ∗ emp) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
  dsimp only [SnOutPost, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
  simp only [List.map_cons, List.map_nil, hOut, snTruncate_of_fit (by omega : (u04XBodyBytes c).length + 1 ≤ 9),
    hBodyLen, List.length_append, List.length_singleton, show 9 - (8 + 1) = 0 from rfl,
    show ¬ (9 = 0) from by decide, ↓reduceIte, AtomSep.ptsToUninit_zero]
  sep_perm

public theorem zig_snprintf_u04X_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfBundlePlacement b pl) (hctx : ctx ⊢ ZigSnprintfBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (bufPtr fmtPtr : BitVec 64) (fmtDq : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx (zigSnprintfU04XSpec bufPtr fmtPtr fmtDq c) :=
  zig_snprintf_u04X_ok hpl.toCanonical (Entails.trans hctx (zigSnprintfCtx_of_bundle hMatch))
    hMemset hMemcpy hStrnlen bufPtr fmtPtr fmtDq c

/-! ## 8. FP-Capable Atom Bundles (`ZigSnprintfF128Bundle`, `ZigSnprintfFpAtomBundle`) & Callee Wiring -/

open VerifiedLibraries.Musl.F128

/-- Bundle of all IEEE-754 `binary128` (`compiler_rt`) and musl `frexpl` code and `.rodata` atoms
    invoked by `printf_core` and `pop_arg` on decimal floating-point directives (`%e`/`%E`/`%f`/`%F`/
    `%g`/`%G`). Shared internal atoms (e.g. `add_f128`, `__eqtf2`/`__netf2`, or `.rodata` constants)
    may be supplied identically across fields because `loaded` is `SepPersistent`. -/
public structure ZigSnprintfF128Bundle where
  signbitlAtom        : CodeAtom
  fpclassifylAtom     : CodeAtom
  frexplAtom          : CodeAtom
  unordtf2Atom        : CodeAtom
  floatsitfAtom       : CodeAtom
  floatsitfZeroAtom   : ObjDataAtom
  multf3Atom          : CodeAtom
  mulQnanAtom         : ObjDataAtom
  eqtf2Atom           : CodeAtom
  eqtf2Rodata         : F128CmpRodataBundle
  extenddftf2Atom     : CodeAtom
  netf2Atom           : CodeAtom
  netf2Rodata         : F128CmpRodataBundle
  fixunstfsiAtom      : CodeAtom
  floatunsitfAtom     : CodeAtom
  floatunsitfZeroAtom : ObjDataAtom
  subtf3Atom          : CodeAtom
  subAddf128Atom      : CodeAtom
  subRodata           : F128AddRodataBundle
  addtf3Atom          : CodeAtom
  addf128Atom         : CodeAtom
  addRodata           : F128AddRodataBundle
  fixtfsiAtom         : CodeAtom
  divtf3Atom          : CodeAtom
  divQnanAtom         : ObjDataAtom

/-- Persistent code + `.rodata` ownership for all 15 `F128`/`frexpl` callees in `b`. -/
@[expose] public def ZigSnprintfF128Bundle.loaded (b : ZigSnprintfF128Bundle) (pl : LinkPlacement) :
    SepProp :=
  CodeAtomLoaded b.signbitlAtom pl ∗
  CodeAtomLoaded b.fpclassifylAtom pl ∗
  CodeAtomLoaded b.frexplAtom pl ∗
  CodeAtomLoaded b.unordtf2Atom pl ∗
  CodeAtomLoaded b.floatsitfAtom pl ∗
  RODataAtomLoaded b.floatsitfZeroAtom pl ∗
  CodeAtomLoaded b.multf3Atom pl ∗
  RODataAtomLoaded b.mulQnanAtom pl ∗
  CodeAtomLoaded b.eqtf2Atom pl ∗
  b.eqtf2Rodata.loaded pl ∗
  CodeAtomLoaded b.extenddftf2Atom pl ∗
  CodeAtomLoaded b.netf2Atom pl ∗
  b.netf2Rodata.loaded pl ∗
  CodeAtomLoaded b.fixunstfsiAtom pl ∗
  CodeAtomLoaded b.floatunsitfAtom pl ∗
  RODataAtomLoaded b.floatunsitfZeroAtom pl ∗
  CodeAtomLoaded b.subtf3Atom pl ∗
  CodeAtomLoaded b.subAddf128Atom pl ∗
  b.subRodata.loaded pl ∗
  CodeAtomLoaded b.addtf3Atom pl ∗
  CodeAtomLoaded b.addf128Atom pl ∗
  b.addRodata.loaded pl ∗
  CodeAtomLoaded b.fixtfsiAtom pl ∗
  CodeAtomLoaded b.divtf3Atom pl ∗
  RODataAtomLoaded b.divQnanAtom pl

public instance instSepPersistentZigSnprintfF128BundleLoaded (b : ZigSnprintfF128Bundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold ZigSnprintfF128Bundle.loaded; infer_instance

/-- Symbol-address side conditions for all 15 `F128`/`frexpl` callees in `b`. -/
@[expose] public def ZigSnprintfF128Bundle.symsOk (b : ZigSnprintfF128Bundle) (pl : LinkPlacement) :
    Prop :=
  pl.symAddr "__signbitl" = pl.atomAddr b.signbitlAtom.id ∧
  pl.symAddr "__fpclassifyl" = pl.atomAddr b.fpclassifylAtom.id ∧
  pl.symAddr "frexpl" = pl.atomAddr b.frexplAtom.id ∧
  pl.symAddr "__unordtf2" = pl.atomAddr b.unordtf2Atom.id ∧
  pl.symAddr "__floatsitf" = pl.atomAddr b.floatsitfAtom.id ∧
  pl.symAddr "__multf3" = pl.atomAddr b.multf3Atom.id ∧
  pl.symAddr "__eqtf2" = pl.atomAddr b.eqtf2Atom.id ∧
  pl.symAddr "__extenddftf2" = pl.atomAddr b.extenddftf2Atom.id ∧
  pl.symAddr "__netf2" = pl.atomAddr b.netf2Atom.id ∧
  pl.symAddr "__fixunstfsi" = pl.atomAddr b.fixunstfsiAtom.id ∧
  pl.symAddr "__floatunsitf" = pl.atomAddr b.floatunsitfAtom.id ∧
  pl.symAddr "__subtf3" = pl.atomAddr b.subtf3Atom.id ∧
  pl.symAddr "__addtf3" = pl.atomAddr b.addtf3Atom.id ∧
  pl.symAddr "__fixtfsi" = pl.atomAddr b.fixtfsiAtom.id ∧
  pl.symAddr "__divtf3" = pl.atomAddr b.divtf3Atom.id

/-- Veneer-absence side conditions for `frexpl`, `__addtf3`, and `__subtf3` in `b`. -/
@[expose] public def ZigSnprintfF128Bundle.veneersNone (b : ZigSnprintfF128Bundle)
    (pl : LinkPlacement) : Prop :=
  pl.veneerAt b.frexplAtom.id 0x1c = none ∧
  (∀ off, pl.veneerAt b.subtf3Atom.id off = none) ∧
  (∀ off, pl.veneerAt b.addtf3Atom.id off = none)

/-- Decidable check that all 15 `F128`/`frexpl` code and `.rodata` atoms in `b` match their
    canonical Zig 0.17.1 templates. -/
@[expose] public def ZigSnprintfF128Bundle.matchesAll (b : ZigSnprintfF128Bundle) : Bool :=
  matchesNoRelocAtom signbitlCanonAtom b.signbitlAtom &&
  matchesNoRelocAtom fpclassifylCanonAtom b.fpclassifylAtom &&
  matchesCodeAtomTemplate (fun _ => b.frexplAtom.id) frexplCanonAtom b.frexplAtom &&
  matchesNoRelocAtom unordtf2CanonAtom b.unordtf2Atom &&
  matchesCodeAtomTemplate (floatsitfIdMap b.floatsitfAtom.id b.floatsitfZeroAtom.id)
    floatsitfCanonAtom b.floatsitfAtom &&
  matchesRODataAtomTemplate (floatsitfIdMap b.floatsitfAtom.id b.floatsitfZeroAtom.id)
    cst16ZeroCanonAtom b.floatsitfZeroAtom &&
  matchesCodeAtomTemplate (multf3IdMap b.multf3Atom.id b.mulQnanAtom.id)
    multf3CanonAtom b.multf3Atom &&
  matchesRODataAtomTemplate (multf3IdMap b.multf3Atom.id b.mulQnanAtom.id)
    cst16QnanCanonAtom b.mulQnanAtom &&
  b.eqtf2Rodata.matchesCmptf2 b.eqtf2Atom &&
  matchesNoRelocAtom extenddftf2CanonAtom b.extenddftf2Atom &&
  b.netf2Rodata.matchesCmptf2 b.netf2Atom &&
  matchesNoRelocAtom fixunstfsiCanonAtom b.fixunstfsiAtom &&
  matchesCodeAtomTemplate (floatunsitfIdMap b.floatunsitfAtom.id b.floatunsitfZeroAtom.id)
    floatunsitfCanonAtom b.floatunsitfAtom &&
  matchesRODataAtomTemplate (floatunsitfIdMap b.floatunsitfAtom.id b.floatunsitfZeroAtom.id)
    cst16ZeroCanonAtom b.floatunsitfZeroAtom &&
  b.subRodata.matchesSubtf3Bundle b.subtf3Atom b.subAddf128Atom &&
  b.addRodata.matchesAddtf3Bundle b.addtf3Atom b.addf128Atom &&
  matchesNoRelocAtom fixtfsiCanonAtom b.fixtfsiAtom &&
  matchesCodeAtomTemplate (divtf3IdMap b.divtf3Atom.id b.divQnanAtom.id)
    divtf3CanonAtom b.divtf3Atom &&
  matchesRODataAtomTemplate (divtf3IdMap b.divtf3Atom.id b.divQnanAtom.id)
    cst16QnanCanonAtom b.divQnanAtom

/-- Build `PrintfCoreF128Callees` directly from a matched `ZigSnprintfF128Bundle` on any placement
    `pl` (and any `remapAtomPlacement idMap pl`, since `symAddr` is preserved). -/
public theorem printfCoreF128Callees_of_bundle {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {b : ZigSnprintfF128Bundle}
    (hMatch : b.matchesAll = true := by decide)
    (hSyms : b.symsOk pl) (hVens : b.veneersNone pl)
    (hLoaded : ctx ⊢ b.loaded pl) :
    PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl) := by
  unfold ZigSnprintfF128Bundle.matchesAll at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmSign, hmCls⟩, hmFrexp⟩, hmUnord⟩, hmFsiC⟩, hmFsiZ⟩,
    hmMulC⟩, hmMulQ⟩, hmEq⟩, hmExt⟩, hmNe⟩, hmFixu⟩, hmFusiC⟩, hmFusiZ⟩,
    hmSub⟩, hmAdd⟩, hmFixs⟩, hmDivC⟩, hmDivQ⟩ := hMatch
  obtain ⟨hsSign, hsCls, hsFrexp, hsUnord, hsFsi, hsMul, hsEq, hsExt, hsNe,
    hsFixu, hsFusi, hsSub, hsAdd, hsFixs, hsDiv⟩ := hSyms
  obtain ⟨hvFrexp, hvSub, hvAdd⟩ := hVens
  have hSubVen : ctx ⊢ AtomVeneersLoaded b.subtf3Atom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hvSub)
  have hAddVen : ctx ⊢ AtomVeneersLoaded b.addtf3Atom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hvAdd)
  exact {
    hSignbitl := signbitl_codeAtom_sym_ok hsSign
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm)) hmSign
    hFpclassifyl := fpclassifyl_codeAtom_sym_ok hsCls
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm)) hmCls
    hFrexpl := fun ePtr oldE => frexpl_bundle_sym_ok hsFrexp hsUnord
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hvFrexp ePtr oldE hmFrexp hmUnord
    hFloatsitf := floatsitf_codeAtom_sym_ok hsFsi
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmFsiC hmFsiZ
    hMultf3 := multf3_carryOk_codeAtom_sym_ok hsMul
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmMulC hmMulQ
    hEqtf2 := cmptf2_codeAtom_sym_ok hsEq
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmEq
    hExtenddftf2 := extenddftf2_codeAtom_sym_ok hsExt
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm)) hmExt
    hNetf2 := cmptf2_codeAtom_sym_ok hsNe
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmNe
    hFixunstfsi := fixunstfsi_codeAtom_sym_ok hsFixu
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm)) hmFixu
    hFloatunsitf := floatunsitf_codeAtom_sym_ok hsFusi
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmFusiC hmFusiZ
    hSubtf3 := subtf3_codeAtom_sym_ok hsSub
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hSubVen
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmSub
    hAddtf3 := addtf3_codeAtom_sym_ok hsAdd
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hAddVen
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmAdd
    hFixtfsi := fixtfsi_codeAtom_sym_ok hsFixs
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm)) hmFixs
    hDivtf3 := divtf3_codeAtom_sym_ok hsDiv
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      (Entails.trans hLoaded (by unfold ZigSnprintfF128Bundle.loaded; sep_perm))
      hmDivC hmDivQ
  }

/-- Combined arbitrary-atom bundle for FP-capable Zig 0.17.1 / musl 1.2.5 `printf_core` /
    `vfprintf` / `vsnprintf` / `snprintf`: pairs the base 9-code + 10-`.rodata`
    `ZigSnprintfAtomBundle` with the 6 float `.rodata` atoms (`ZigSnprintfFloatRodataBundle`) and
    the 15 `F128`/`frexpl` callees (`ZigSnprintfF128Bundle`). -/
public structure ZigSnprintfFpAtomBundle where
  base        : ZigSnprintfAtomBundle
  floatRodata : ZigSnprintfFloatRodataBundle
  f128        : ZigSnprintfF128Bundle

/-- Decidable check that all atoms in `b` (base snprintf, float `.rodata` under `b.base.idMap`,
    and all 15 `F128`/`frexpl` callees) match the canonical Zig 0.17.1 / musl 1.2.5 templates. -/
@[expose] public def ZigSnprintfFpAtomBundle.matches (b : ZigSnprintfFpAtomBundle) : Bool :=
  b.base.matches && b.floatRodata.matchesWith b.base.idMap && b.f128.matchesAll

/-- Persistent context for a caller's `ZigSnprintfFpAtomBundle`. -/
@[expose] public def ZigSnprintfFpBundleCtx (b : ZigSnprintfFpAtomBundle) (pl : LinkPlacement) :
    SepProp :=
  ZigSnprintfBundleCtx b.base pl ∗
  ZigSnprintfFloatRodataBundleCtx b.floatRodata pl ∗
  b.f128.loaded pl

public instance instSepPersistentZigSnprintfFpBundleCtx (b : ZigSnprintfFpAtomBundle)
    (pl : LinkPlacement) : SepPersistent (ZigSnprintfFpBundleCtx b pl) := by
  unfold ZigSnprintfFpBundleCtx; infer_instance

/-- Linker placement side conditions for an arbitrary caller `ZigSnprintfFpAtomBundle`. -/
public structure ZigSnprintfFpBundlePlacement (b : ZigSnprintfFpAtomBundle) (pl : LinkPlacement) :
    Prop extends ZigSnprintfBundlePlacement b.base pl where
  f128_syms : b.f128.symsOk pl

private theorem ZigSnprintfFpBundlePlacement.f128_veneersNone {b : ZigSnprintfFpAtomBundle}
    {pl : LinkPlacement} (hpl : ZigSnprintfFpBundlePlacement b pl) :
    b.f128.veneersNone pl :=
  ⟨hpl.veneer_none _ _, fun off => hpl.veneer_none _ off, fun off => hpl.veneer_none _ off⟩

/-- Transport `PrintfCoreF128Callees` across `remapAtomPlacement idMap pl` (which leaves every
    `symAddr` unchanged). -/
public theorem printfCoreF128Callees_remap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {idMap : AtomId → AtomId}
    (h : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl)) :
    PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement idMap pl)) :=
  { hSignbitl := h.hSignbitl
    hFpclassifyl := h.hFpclassifyl
    hFrexpl := h.hFrexpl
    hFloatsitf := h.hFloatsitf
    hMultf3 := h.hMultf3
    hEqtf2 := h.hEqtf2
    hExtenddftf2 := h.hExtenddftf2
    hNetf2 := h.hNetf2
    hFixunstfsi := h.hFixunstfsi
    hFloatunsitf := h.hFloatunsitf
    hSubtf3 := h.hSubtf3
    hAddtf3 := h.hAddtf3
    hFixtfsi := h.hFixtfsi
    hDivtf3 := h.hDivtf3 }

/-- Wire `PrintfCoreFpCallees` from canonical `ZigSnprintfPlacement` + `ZigSnprintfCtx` plus
    `PrintfCoreF128Callees` and external `memset`/`memcpy`/`strnlen`. -/
public theorem printfCoreFpCallees_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr zigSnWriteAtom.id) :
    PrintfCoreFpCallees onExit ctx (printfCoreSymAddr pl) sc vc := by
  have hTowrite : ∀ (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
      (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (acc : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail false acc) := by
    intro fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail acc
    rw [hpl.sym_towrite]
    exact zig_towrite_ok onExit pl ctx
      (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail false acc
  have hSnWriteOk : ∀ srcAddr dq acc srcBytes,
      AbiCallOk onExit sc.snWriteAddr ctx
        (zigSnWriteSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
          srcAddr sc.fBufSize sc.bufCap sc.tail dq acc srcBytes) := by
    intro srcAddr dq acc srcBytes
    have h := zig_sn_write_ok onExit pl ctx
      (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      (hpl.veneer_none zigSnWriteAtom.id) hMemcpy
      sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf srcAddr
      sc.fBufSize sc.bufCap sc.tail dq acc srcBytes
    rwa [← hSnWrite] at h
  have hFwritex : ∀ srcAddr dq td acc srcBytes,
      AbiCallOk onExit (printfCoreSymAddr pl symFwritex) ctx
        (zigFwritexSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
          srcAddr sc.fBufSize sc.bufCap sc.tail dq td acc srcBytes) .sysv := by
    intro srcAddr dq td acc srcBytes
    change AbiCallOk onExit (pl.symAddr "__fwritex") ctx _ .sysv
    rw [hpl.sym_fwritex]
    exact zig_fwritex_ok
      (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      (hpl.veneer_none zigFwritexAtom.id) hTowrite hMemcpy
      sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf srcAddr
      sc.fBufSize sc.bufCap sc.tail dq td acc srcBytes
      (hSnWriteOk srcAddr dq acc srcBytes)
  exact {
    hFwritex := hFwritex
    hPopArgInt := fun p =>
      zig_pop_arg_fp_int_ok
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigPopArgAtom.id)
        p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.st p.hHas
    hPopArgDbl := fun p =>
      zig_pop_arg_dbl_ok
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigPopArgAtom.id)
        hF128.hExtenddftf2
        p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.hHas
    hPopArgLdbl := fun p =>
      zig_pop_arg_ldbl_ok
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigPopArgAtom.id)
        p.argAddr vc.apAddr vc.grTop vc.vrTop vc.stackBase vc.dq
        vc.gprSlots vc.vrSlots vc.stackSlots p.grIdx p.vrIdx p.stkIdx p.hHas
    hPad := fun td acc c w l fl =>
      zig_pad_ok
        (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigPadAtom.id) hMemset
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        sc.fBufSize sc.bufCap sc.tail td acc c w l fl
        (fun srcAddr dq td' acc' srcBytes => hFwritex srcAddr dq td' acc' srcBytes)
    hStrnlen := hStrnlen
    f128 := hF128
  }

/-- Wire `PrintfCoreFpCallees` on `remapAtomPlacement b.base.idMap pl` from a matched
    `ZigSnprintfFpAtomBundle`. -/
public theorem printfCoreFpCallees_of_bundle {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr b.base.sn_write.id) :
    PrintfCoreFpCallees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) sc vc := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, _⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  have hSwC : sc.snWriteAddr = (remapAtomPlacement b.base.idMap pl).atomAddr zigSnWriteAtom.id := by
    simpa [remapAtomPlacement, bundle_idMap_snWrite] using hSnWrite
  exact printfCoreFpCallees_of_ctx hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    hF128 hMemset hMemcpy hStrnlen sc vc hSwC

/-! ## 9. Full & Bundle FP Call-Graph Theorems (`printf_core`, `vfprintf`, `vsnprintf`, `snprintf`) -/

/-- Closed canonical FP-capable Pass-2 (`f ≠ 0`) theorem for `printf_core`. -/
public theorem zig_printf_core_pass2_fp_full_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr zigSnWriteAtom.id)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
      (zigPrintfCorePass2FpSpec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq
        grIdx0 vrIdx0 stkIdx0 items mems acc) .sysv :=
  zig_printf_core_pass2_fp_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigPrintfCoreAtom.id)
    hctx hFloatRo sc vc
    (printfCoreFpCallees_of_ctx hpl hctx hF128 hMemset hMemcpy hStrnlen sc vc hSnWrite)
    fmtAddr nlArgAddr nlTypeAddr fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc

/-- Arbitrary-atom bundle FP-capable Pass-2 (`f ≠ 0`) theorem for `printf_core`. -/
public theorem zig_printf_core_pass2_fp_bundle_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr b.base.sn_write.id)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr b.base.printf_core.id) ctx
      (zigPrintfCorePass2FpSpec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq
        grIdx0 vrIdx0 stkIdx0 items mems acc) .sysv := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hAddr : pl.atomAddr b.base.printf_core.id =
      (remapAtomPlacement b.base.idMap pl).atomAddr zigPrintfCoreAtom.id := by
    simp [remapAtomPlacement, bundle_idMap_printfCore]
  have hSwC : sc.snWriteAddr = (remapAtomPlacement b.base.idMap pl).atomAddr zigSnWriteAtom.id := by
    simpa [remapAtomPlacement, bundle_idMap_snWrite] using hSnWrite
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  rw [hAddr]
  exact zig_printf_core_pass2_fp_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen sc vc hSwC fmtAddr nlArgAddr nlTypeAddr fmtDq
    grIdx0 vrIdx0 stkIdx0 items mems acc

/-- Closed canonical FP-capable `vfprintf` theorem at `pl.symAddr "vfprintf"`. -/
public theorem zig_vfprintf_fp_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr zigSnWriteAtom.id)
    (fmtAddr : BitVec 64) (fmtDq lockDq : Dfrac) (towriteDone : Bool)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "vfprintf") ctx
      (zigVfprintfFpSpec sc vc fmtAddr fmtDq lockDq towriteDone grIdx0 vrIdx0 stkIdx0 items mems acc) := by
  rw [hpl.sym_vfprintf]
  refine zig_vfprintf_fp_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigVfprintfAtom.id)
    sc vc fmtAddr fmtDq lockDq towriteDone grIdx0 vrIdx0 stkIdx0 items mems acc
    (fun ap2 nlArg nlType =>
      zig_printf_core_pass1_ctx_ok hpl hctx fmtAddr ap2 nlArg nlType fmtDq items)
    (fun fBuf ap2 nlArg nlType =>
      zig_printf_core_pass2_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
        { sc with fBuf := fBuf, fBufSize := 80 } { vc with apAddr := ap2 } hSnWrite
        fmtAddr nlArg nlType fmtDq grIdx0 vrIdx0 stkIdx0 items mems acc)
    (fun fBuf => by
      rw [hpl.sym_towrite]
      exact zig_towrite_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 80 sc.bufCap sc.tail false acc)
    (fun fBuf => by
      have hSw := zig_sn_write_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigSnWriteAtom.id) hMemcpy
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr fBuf 0#64 80
        sc.bufCap sc.tail .full (acc ++ fmtItemsBytes items (mems.map FmtArgMem.toArg)) []
      rwa [← hSnWrite] at hSw)

/-- Arbitrary-atom bundle FP-capable `vfprintf` theorem at `pl.symAddr "vfprintf"`. -/
public theorem zig_vfprintf_fp_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaFpCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr b.base.sn_write.id)
    (fmtAddr : BitVec 64) (fmtDq lockDq : Dfrac) (towriteDone : Bool)
    (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "vfprintf") ctx
      (zigVfprintfFpSpec sc vc fmtAddr fmtDq lockDq towriteDone grIdx0 vrIdx0 stkIdx0 items mems acc) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hSwC : sc.snWriteAddr = (remapAtomPlacement b.base.idMap pl).atomAddr zigSnWriteAtom.id := by
    simpa [remapAtomPlacement, bundle_idMap_snWrite] using hSnWrite
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_vfprintf_fp_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen sc vc hSwC fmtAddr fmtDq lockDq towriteDone
    grIdx0 vrIdx0 stkIdx0 items mems acc

/-- Closed canonical FP-capable `vsnprintf` theorem at `pl.symAddr "vsnprintf"`. -/
public theorem zig_vsnprintf_fp_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaFpCfg) (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (zigVsnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems) := by
  rw [hpl.sym_vsnprintf]
  exact zig_vsnprintf_fp_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigVsnprintfAtom.id)
    outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems hMemset
    (fun ab0 => zig_vfprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen _ _ rfl
      fmtAddr fmtDq .full false grIdx0 vrIdx0 stkIdx0 items mems [])

/-- Arbitrary-atom bundle FP-capable `vsnprintf` theorem at `pl.symAddr "vsnprintf"`. -/
public theorem zig_vsnprintf_fp_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (vc : VaFpCfg) (grIdx0 vrIdx0 stkIdx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "vsnprintf") ctx
      (zigVsnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq vc grIdx0 vrIdx0 stkIdx0 items mems) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_vsnprintf_fp_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq vc
    grIdx0 vrIdx0 stkIdx0 items mems

/-- Closed canonical FP-capable `snprintf` theorem at `pl.symAddr "snprintf"`. -/
public theorem zig_snprintf_fp_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) := by
  rw [hpl.sym_snprintf]
  exact zig_snprintf_fp_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (hpl.veneer_none zigSnprintfAtom.id)
    outBuf fmtAddr bufCap tail fmtDq stackSlots items mems
    (fun vc => zig_vsnprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq vc 0 0 0 items mems)

/-- Arbitrary-atom bundle FP-capable `snprintf` theorem at `pl.symAddr "snprintf"`. -/
public theorem zig_snprintf_fp_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (stackSlots : List (BitVec 64))
    (items : List FmtItem) (mems : List FmtArgMem) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq stackSlots items mems) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_fp_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq stackSlots items mems

/-! ## 10. Turnkey Floating-Point Formatting Corollaries (`%g`, `%.*g`, `%.17g`, `%#.0f`, general) -/

private theorem natToBaseBytes_go_length_le (b : Nat) :
    ∀ (fuel cur : Nat) (acc : List (BitVec 8)),
      (FmtFp.natToBaseBytes.go b fuel cur acc).length ≤ acc.length + fuel
  | 0, _, acc => by simp [FmtFp.natToBaseBytes.go]
  | fuel + 1, cur, acc => by
    unfold FmtFp.natToBaseBytes.go
    dsimp only
    split
    · simp only [List.length_cons]; omega
    · have ih := natToBaseBytes_go_length_le b fuel (cur / b)
        ((if cur % b < 10 then BitVec.ofNat 8 (0x30 + cur % b) else BitVec.ofNat 8 (0x61 + (cur % b - 10))) :: acc)
      simp only [List.length_cons] at ih; omega

private theorem natToBaseBytes_length_le (v base padLen : Nat) :
    (FmtFp.natToBaseBytes v base padLen).length ≤ max padLen (Nat.log2 v + 2) := by
  unfold FmtFp.natToBaseBytes
  dsimp only
  have hGo := natToBaseBytes_go_length_le (if base < 2 then 10 else base) (Nat.log2 v + 2) v []
  simp only [List.length_nil, Nat.zero_add] at hGo
  rw [List.length_append]
  by_cases hLt : (FmtFp.natToBaseBytes.go (if base < 2 then 10 else base) (Nat.log2 v + 2) v []).length < padLen
  · simp only [hLt, ↓reduceIte, List.length_replicate]; omega
  · simp only [hLt, ↓reduceIte, List.length_nil]; omega

private theorem fmtU32MinDigits_length_le (n : Nat) (h : n < 2 ^ 32) :
    (FmtFp.fmtU32MinDigits n).length ≤ 33 := by
  unfold FmtFp.fmtU32MinDigits
  split
  · decide
  · have hNb := natToBaseBytes_length_le n 10 1
    have hLog : Nat.log2 n ≤ 31 := by
      by_cases h0 : n = 0
      · simp [h0]
      · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr h)
    omega

private theorem fmtU32Pad9Digits_length_le (n : Nat) (h : n < 2 ^ 32) :
    (FmtFp.fmtU32Pad9Digits n).length ≤ 33 := by
  unfold FmtFp.fmtU32Pad9Digits
  have hNb := natToBaseBytes_length_le n 10 9
  have hLog : Nat.log2 n ≤ 31 := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr h)
  omega

private theorem shlLoop_aIdx_le (e2 : Nat) : ∀ (aIdx : Nat) (ls : List (BitVec 32)),
    (FmtFp.shlLoop e2 aIdx ls).1 ≤ aIdx := by
  induction e2 using Nat.strongRecOn with
  | ind n ih =>
    intro aIdx ls
    cases n with
    | zero => simp [FmtFp.shlLoop]
    | succ e2' =>
      rw [FmtFp.shlLoop]
      dsimp only
      split
      · exact Nat.le_trans (ih _ (by omega) _ _) (Nat.sub_le _ _)
      · exact ih _ (by omega) _ _

private theorem shrLoop_aIdx_le (isF : Bool) (rIdx dCap : Nat) (negE2 : Nat) :
    ∀ (aIdx : Nat) (ls : List (BitVec 32)),
      (FmtFp.shrLoop isF rIdx dCap negE2 aIdx ls).1 ≤ aIdx + negE2 := by
  induction negE2 using Nat.strongRecOn with
  | ind n ih =>
    intro aIdx ls
    cases n with
    | zero => simp [FmtFp.shrLoop]
    | succ negE2' =>
      rw [FmtFp.shrLoop]
      dsimp only
      have hDec : negE2' + 1 - min 9 (negE2' + 1) < negE2' + 1 := by omega
      cases hInner : (FmtFp.shrInner (min 9 (negE2' + 1)) 0#32 ls).1 with
      | nil =>
        dsimp only
        exact Nat.le_trans (ih _ hDec aIdx _) (by omega)
      | cons h tl =>
        dsimp only
        split
        · exact Nat.le_trans (ih _ hDec (aIdx + 1) _) (by omega)
        · exact Nat.le_trans (ih _ hDec aIdx _) (by omega)

private theorem carryProp_go_aIdx_le : ∀ (idx a : Nat) (ls : List (BitVec 32)),
    (FmtFp.carryProp.go idx a ls).1 ≤ a
  | 0, a, ls => by unfold FmtFp.carryProp.go; split <;> dsimp only <;> omega
  | idx + 1, a, ls => by
    unfold FmtFp.carryProp.go; dsimp only
    split
    · exact Nat.le_refl _
    · exact carryProp_go_aIdx_le idx a _

private theorem floorLog10Limb_le_8 (n : Nat) : FmtFp.floorLog10Limb n ≤ 8 := by
  unfold FmtFp.floorLog10Limb
  repeat (first | split | omega)

private theorem fmtFpCalcE_abs_le (aIdx rIdx : Nat) (ls : List (BitVec 32)) :
    (FmtFp.fmtFpCalcE aIdx rIdx ls).natAbs ≤ 9 * (rIdx + aIdx) + 8 := by
  unfold FmtFp.fmtFpCalcE
  cases ls with
  | nil => exact Nat.zero_le _
  | cons l0 _ =>
    dsimp only
    have h8 := floorLog10Limb_le_8 l0.toNat
    change (9 * ((rIdx : Int) - (aIdx : Int)) + (FmtFp.floorLog10Limb l0.toNat : Int)).natAbs ≤
      9 * (rIdx + aIdx) + 8
    omega

private theorem ite_triple_snd2_le {P : Prop} [Decidable P] {M : Nat}
    (x y : Nat × List (BitVec 32) × Int)
    (hx : x.2.2.natAbs ≤ M) (hy : y.2.2.natAbs ≤ M) :
    (if P then x else y).2.2.natAbs ≤ M := by
  split <;> assumption

private theorem ite_true_of {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by split; rfl; contradiction

private theorem ite_false_of {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split; contradiction; rfl

private theorem roundBranch_e_abs_le (aIdx rIdx relD sumD : Nat) (ls : List (BitVec 32)) :
    (let p : Nat × List (BitVec 32) :=
      if sumD ≤ 999999999 then (aIdx, (ls.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
      else if relD == 0 then (aIdx - 1, 1#32 :: (ls.set 0 0#32).take 1)
      else
        let (a', l') := FmtFp.carryProp aIdx ((ls.set relD 0#32).take (relD + 1)) (relD - 1)
        (a', l')
     (FmtFp.fmtFpCalcE p.1 rIdx p.2).natAbs ≤ 9 * (rIdx + aIdx) + 8) := by
  dsimp only
  by_cases h1 : sumD ≤ 999999999
  · rw [ite_true_of h1]; exact fmtFpCalcE_abs_le aIdx rIdx _
  · rw [ite_false_of h1]
    by_cases h2 : (relD == 0) = true
    · rw [ite_true_of h2]
      exact Nat.le_trans (fmtFpCalcE_abs_le (aIdx - 1) rIdx _) (by omega)
    · rw [ite_false_of h2]
      have hc := carryProp_go_aIdx_le (relD - 1) aIdx ((ls.set relD 0#32).take (relD + 1))
      have h := fmtFpCalcE_abs_le
        (FmtFp.carryProp aIdx ((ls.set relD 0#32).take (relD + 1)) (relD - 1)).1 rIdx
        (FmtFp.carryProp aIdx ((ls.set relD 0#32).take (relD + 1)) (relD - 1)).2
      unfold FmtFp.carryProp at h ⊢
      dsimp only
      omega

private theorem fmtFpRoundPhase_e_abs_le (rIdx aIdx p0 : Nat) (pNz : Bool) (tLower : BitVec 32)
    (ls : List (BitVec 32)) :
    (FmtFp.fmtFpRoundPhase rIdx aIdx p0 pNz tLower ls).2.2.natAbs ≤ 9 * (rIdx + aIdx) + 8 := by
  unfold FmtFp.fmtFpRoundPhase
  exact ite_triple_snd2_le _ _ (fmtFpCalcE_abs_le aIdx rIdx ls) <|
    ite_triple_snd2_le _ _ (fmtFpCalcE_abs_le aIdx rIdx ls) <|
    ite_triple_snd2_le _ _ (fmtFpCalcE_abs_le aIdx rIdx ls) <|
    ite_triple_snd2_le _ _ (fmtFpCalcE_abs_le aIdx rIdx ls) <|
    roundBranch_e_abs_le aIdx rIdx _ _ ls

private theorem fmtFpAdjustG_p_le (rIdx aIdx p0 : Nat) (fl t : BitVec 32)
    (ls : List (BitVec 32)) (e : Int) :
    (FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t ls e).2 ≤ p0 + 4 := by
  unfold FmtFp.fmtFpAdjustG
  by_cases hG : ((t ||| 0x20#32) != 0x67#32) = true
  · rw [ite_true_of hG]; dsimp only; omega
  · rw [ite_false_of hG]; dsimp only
    have hP2 : ∀ (p1 : Nat), p1 ≤ p0 + 1 →
        (if (decide (Int.ofNat p1 > e) && decide (e ≥ -4)) = true
          then (t - 1#32, (Int.ofNat p1 - 1 - e).toNat)
          else (t - 2#32, p1 - 1)).2 ≤ p0 + 4 := by
      intro p1 hp1
      by_cases hC : (decide (Int.ofNat p1 > e) && decide (e ≥ -4)) = true
      · rw [ite_true_of hC]; dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        change (((p1 : Int) - 1 - e).toNat) ≤ p0 + 4
        have h1 : (p1 : Int) > e := hC.1
        have h2 : e ≥ -4 := hC.2
        omega
      · rw [ite_false_of hC]; dsimp only; omega
    have hP1 : (if (p0 == 0) = true then 1 else p0) ≤ p0 + 1 := by
      by_cases h0 : (p0 == 0) = true
      · rw [ite_true_of h0]; omega
      · rw [ite_false_of h0]; omega
    have hBase := hP2 _ hP1
    by_cases hAlt : ((fl &&& FmtFp.flAltForm) != 0#32) = true
    · rw [ite_true_of hAlt]; exact hBase
    · rw [ite_false_of hAlt]; exact Nat.le_trans (Nat.min_le_left _ _) hBase

private theorem emitFrac_length_le_gen (rem : Nat) (ls : List (BitVec 32)) :
    (FmtFp.fmtFpBodyF.emitFrac rem ls).length ≤ 4 * rem := by
  induction ls generalizing rem with
  | nil => simp [FmtFp.fmtFpBodyF.emitFrac]; omega
  | cons l ls ih =>
    unfold FmtFp.fmtFpBodyF.emitFrac
    dsimp only
    split
    · simp
    · split
      · simp; omega
      · simp only [List.length_append]
        have hPad := fmtU32Pad9Digits_length_le l.toNat l.isLt
        have hRec := ih (rem - 9)
        omega

private theorem emitRest_length_le_gen (rem : Nat) (ls : List (BitVec 32)) :
    (FmtFp.fmtFpBodyE.emitRest rem ls).length ≤ 4 * rem := by
  induction ls generalizing rem with
  | nil => simp [FmtFp.fmtFpBodyE.emitRest]; omega
  | cons l ls ih =>
    unfold FmtFp.fmtFpBodyE.emitRest
    dsimp only
    split
    · simp
    · split
      · simp; omega
      · simp only [List.length_append]
        have hPad := fmtU32Pad9Digits_length_le l.toNat l.isLt
        have hRec := ih (rem - 9)
        omega

private theorem list_flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem fmtFpBodyF_length_le (rIdx aIdx p' : Nat) (fl : BitVec 32)
    (ls : List (BitVec 32)) (hr : rIdx ≤ 1728) (hp' : p' ≤ 1004) :
    (FmtFp.fmtFpBodyF rIdx aIdx p' fl ls).length ≤ 100000 := by
  unfold FmtFp.fmtFpBodyF
  dsimp only
  have hInt : ((List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
      let idx := min aIdx rIdx + off
      let v := if idx ≥ aIdx && idx < aIdx + ls.length then (ls.getD (idx - aIdx) 0#32).toNat else 0
      if off == 0 then FmtFp.fmtU32MinDigits v else FmtFp.fmtU32Pad9Digits v).length ≤
      (rIdx + 1 - min aIdx rIdx) * 33 := by
    have hFM := list_flatMap_length_le (List.range (rIdx + 1 - min aIdx rIdx))
      (fun off =>
        let idx := min aIdx rIdx + off
        let v := if idx ≥ aIdx && idx < aIdx + ls.length then (ls.getD (idx - aIdx) 0#32).toNat else 0
        if off == 0 then FmtFp.fmtU32MinDigits v else FmtFp.fmtU32Pad9Digits v)
      33 (fun off _ => by
      dsimp only
      have hvLt : (if min aIdx rIdx + off ≥ aIdx && min aIdx rIdx + off < aIdx + ls.length
          then (ls.getD (min aIdx rIdx + off - aIdx) 0#32).toNat else 0) < 2 ^ 32 := by
        split
        · exact (ls.getD _ 0#32).isLt
        · decide
      split
      · exact fmtU32MinDigits_length_le _ hvLt
      · exact fmtU32Pad9Digits_length_le _ hvLt)
    simpa [List.length_range] using hFM
  split
  · exact Nat.le_trans hInt (by omega)
  · simp only [List.length_append, List.length_singleton]
    have hFr := emitFrac_length_le_gen p'
      (if rIdx + 1 < aIdx + ls.length then
        (List.range (aIdx + ls.length - (rIdx + 1))).map fun off =>
          let idx := rIdx + 1 + off
          if idx ≥ aIdx then ls.getD (idx - aIdx) 0#32 else 0#32
      else [])
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hInt (Nat.le_refl 1)) hFr) (by omega)

private theorem fmtFpBodyE_length_le (p' : Nat) (fl t' : BitVec 32) (e3 : Int)
    (ls : List (BitVec 32)) (hp' : p' ≤ 1004) (he : e3.natAbs < 2 ^ 36) :
    (FmtFp.fmtFpBodyE p' fl t' e3 ls).length ≤ 100000 := by
  unfold FmtFp.fmtFpBodyE
  simp only [List.length_append, List.length_singleton]
  have hExp : (FmtFp.fmtFpExpStr t' e3).length ≤ 40 := by
    unfold FmtFp.fmtFpExpStr
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hAbsLt : (if e3 < 0 then (-e3).toNat else e3.toNat) < 2 ^ 36 := by split <;> omega
    have hLog : Nat.log2 (if e3 < 0 then (-e3).toNat else e3.toNat) ≤ 35 := by
      by_cases h0 : (if e3 < 0 then (-e3).toNat else e3.toNat) = 0
      · simp [h0]
      · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr hAbsLt)
    have hNb := natToBaseBytes_length_le (if e3 < 0 then (-e3).toNat else e3.toNat) 10 2
    omega
  have hDot : ∀ (effLimbs : List (BitVec 32)),
      (let firstDs := FmtFp.fmtU32MinDigits (effLimbs.headD 0#32).toNat
       let leadRest := firstDs.drop 1
       if p' == 0 && (fl &&& FmtFp.flAltForm) == 0#32 then ([] : List (BitVec 8))
       else [0x2e#8] ++
         if p' ≤ leadRest.length then leadRest.take p'
         else leadRest ++ FmtFp.fmtFpBodyE.emitRest (p' - leadRest.length) (effLimbs.drop 1)).length ≤ 5000 := by
    intro effLimbs
    dsimp only
    have hHead : (FmtFp.fmtU32MinDigits (effLimbs.headD 0#32).toNat).length ≤ 33 :=
      fmtU32MinDigits_length_le _ (effLimbs.headD 0#32).isLt
    split
    · decide
    · rw [List.length_append, List.length_singleton]
      split
      · rw [List.length_take]; omega
      · rw [List.length_append, List.length_drop]
        have hRest := emitRest_length_le_gen (p' - ((FmtFp.fmtU32MinDigits (effLimbs.headD 0#32).toNat).length - 1)) (effLimbs.drop 1)
        omega
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (hDot _)) hExp) (by omega)

private theorem fmtFpBody_length_le (rIdx aIdx p' : Nat) (fl t' : BitVec 32) (e3 : Int)
    (ls : List (BitVec 32)) (hr : rIdx ≤ 1728) (hp' : p' ≤ 1004) (he : e3.natAbs < 2 ^ 36) :
    (if ((t' ||| 0x20#32) == 0x66#32) = true
      then FmtFp.fmtFpBodyF rIdx aIdx p' fl ls
      else FmtFp.fmtFpBodyE p' fl t' e3 ls).length ≤ 100000 := by
  by_cases hF : ((t' ||| 0x20#32) == 0x66#32) = true
  · rw [ite_true_of hF]; exact fmtFpBodyF_length_le rIdx aIdx p' fl ls hr hp'
  · rw [ite_false_of hF]; exact fmtFpBodyE_length_le p' fl t' e3 ls hp' he

private theorem fmtFpAssemble_length_lt (pref body : List (BitVec 8)) (w fl : BitVec 32)
    (hPref : pref.length ≤ 1) (hBody : body.length ≤ 100000) (hw : w.toNat < 2 ^ 31) :
    (let totalLen : Int := Int.ofNat (pref.length + body.length)
     let padN : Nat := if totalLen < w.toInt then (w.toInt - totalLen).toNat else 0
     let leftSpace := if FmtFp.flPadMask fl == 0#32 then List.replicate padN 0x20#8 else []
     let zeroPad := if FmtFp.flPadMask fl == FmtFp.flZeroPad then List.replicate padN 0x30#8 else []
     let rightSpace := if FmtFp.flPadMask fl == FmtFp.flLeftAdj then List.replicate padN 0x20#8 else []
     leftSpace ++ pref ++ zeroPad ++ body ++ rightSpace).length < 2 ^ 31 := by
  have hwInt : w.toInt = (w.toNat : Int) := by
    unfold BitVec.toInt; simp [show ¬ (2 ^ 32 ≤ 2 * w.toNat) by omega]
  have hPadDisj : ∀ n : Nat,
      (if (FmtFp.flPadMask fl == 0#32) = true then List.replicate n 0x20#8 else []).length +
      (if (FmtFp.flPadMask fl == FmtFp.flZeroPad) = true then List.replicate n 0x30#8 else []).length +
      (if (FmtFp.flPadMask fl == FmtFp.flLeftAdj) = true then List.replicate n 0x20#8 else []).length ≤ n := by
    intro n
    by_cases h1 : FmtFp.flPadMask fl = 0#32
    · simp only [h1, beq_self_eq_true, show (0#32 == FmtFp.flZeroPad) = false from rfl,
        show (0#32 == FmtFp.flLeftAdj) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.length_replicate, List.length_nil]; omega
    · by_cases h2 : FmtFp.flPadMask fl = FmtFp.flZeroPad
      · simp only [h2, beq_self_eq_true, show (FmtFp.flZeroPad == 0#32) = false from rfl,
          show (FmtFp.flZeroPad == FmtFp.flLeftAdj) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.length_replicate, List.length_nil]; omega
      · by_cases h3 : FmtFp.flPadMask fl = FmtFp.flLeftAdj
        · simp only [h3, beq_self_eq_true, show (FmtFp.flLeftAdj == 0#32) = false from rfl,
            show (FmtFp.flLeftAdj == FmtFp.flZeroPad) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.length_replicate, List.length_nil]; omega
        · simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
            Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
  dsimp only
  simp only [List.length_append]
  have hP := hPadDisj (if Int.ofNat (pref.length + body.length) < w.toInt
    then (w.toInt - Int.ofNat (pref.length + body.length)).toNat else 0)
  have hPadLe : (if Int.ofNat (pref.length + body.length) < w.toInt
      then (w.toInt - Int.ofNat (pref.length + body.length)).toNat else 0) +
      (pref.length + body.length) < 2 ^ 31 := by
    change (if ((pref.length + body.length : Nat) : Int) < w.toInt
      then (w.toInt - ((pref.length + body.length : Nat) : Int)).toNat else 0) +
      (pref.length + body.length) < 2 ^ 31
    split <;> omega
  omega

private theorem fmtFpDecBytes_length_lt (y : BitVec 128) (w p fl t : BitVec 32)
    (hw : w.toNat < 2 ^ 31) (hp : p.toInt ≤ 1000) :
    (FmtFp.fmtFpDecBytes y w p fl t).length < 2 ^ 31 := by
  have hwInt : w.toInt = (w.toNat : Int) := by
    unfold BitVec.toInt; simp [show ¬ (2 ^ 32 ≤ 2 * w.toNat) by omega]
  have hPref : (FmtFp.fmtFpPrefixBytes y fl).length ≤ 1 := by
    unfold FmtFp.fmtFpPrefixBytes; repeat (first | split | decide | omega)
  unfold FmtFp.fmtFpDecBytes
  by_cases hSp : (FmtFp.f128Exp y == 0x7fff#15) = true
  · rw [ite_true_of hSp]
    unfold FmtFp.fmtFpSpecialBytes
    dsimp only
    have hWord : (if FmtFp.f128IsNaN (FmtFp.f128Abs y) = true then
        if ((t &&& 0x20#32) != 0#32) = true then ([0x6e#8, 0x61#8, 0x6e#8] : List (BitVec 8))
        else [0x4e#8, 0x41#8, 0x4e#8]
      else
        if ((t &&& 0x20#32) != 0#32) = true then [0x69#8, 0x6e#8, 0x66#8]
        else [0x49#8, 0x4e#8, 0x46#8]).length = 3 := by
      split <;> split <;> decide
    have hLR : ¬ ((fl &&& FmtFp.flLeftAdj) == 0#32 ∧ FmtFp.flPadMask fl == FmtFp.flLeftAdj) := by
      unfold FmtFp.flLeftAdj FmtFp.flPadMask
      simp only [beq_iff_eq]
      intro ⟨h1, h2⟩
      have h3 : (((fl &&& 0x1e000#32) &&& 0xffff3fff#32) &&& 0x2000#32) = 0x2000#32 := by
        rw [h2]; decide
      have h4 : (((fl &&& 0x1e000#32) &&& 0xffff3fff#32) &&& 0x2000#32) = (fl &&& 0x2000#32) := by
        rw [BitVec.and_assoc, BitVec.and_assoc]; rfl
      rw [h4, h1] at h3; cases h3
    have hPadLe : (if Int.ofNat ((FmtFp.fmtFpPrefixBytes y fl).length + 3) < w.toInt
        then (w.toInt - Int.ofNat ((FmtFp.fmtFpPrefixBytes y fl).length + 3)).toNat else 0) +
        ((FmtFp.fmtFpPrefixBytes y fl).length + 3) < 2 ^ 31 := by
      change (if (((FmtFp.fmtFpPrefixBytes y fl).length + 3 : Nat) : Int) < w.toInt
        then (w.toInt - (((FmtFp.fmtFpPrefixBytes y fl).length + 3 : Nat) : Int)).toNat else 0) +
        ((FmtFp.fmtFpPrefixBytes y fl).length + 3) < 2 ^ 31
      split <;> omega
    simp only [List.length_append, hWord]
    by_cases hL : ((fl &&& FmtFp.flLeftAdj) == 0#32) = true
    · have hR : ¬ (FmtFp.flPadMask fl == FmtFp.flLeftAdj) = true := fun hr => hLR ⟨hL, hr⟩
      rw [ite_true_of hL, ite_false_of hR, List.length_replicate, List.length_nil]; omega
    · rw [ite_false_of hL, List.length_nil]
      by_cases hR : (FmtFp.flPadMask fl == FmtFp.flLeftAdj) = true
      · rw [ite_true_of hR, List.length_replicate]; omega
      · rw [ite_false_of hR, List.length_nil]; omega
  · rw [ite_false_of hSp]
    refine fmtFpAssemble_length_lt _ _ w fl hPref ?_ hw
    refine fmtFpBody_length_le _ _ _ fl _ _ _ ?_ ?_ ?_
    · have hR : ∀ e2 : Int, (if e2 ≥ 0 then 1728 else 0) ≤ 1728 := fun _ => by split <;> omega
      exact hR _
    · refine Nat.le_trans (fmtFpAdjustG_p_le _ _ _ fl t _ _) ?_
      by_cases hNeg : p.toInt < 0
      · rw [ite_true_of hNeg]; omega
      · rw [ite_false_of hNeg]; omega
    · refine Nat.lt_of_le_of_lt (fmtFpRoundPhase_e_abs_le _ _ _ _ _ _) ?_
      have hR : ∀ e2 : Int, (if e2 ≥ 0 then 1728 else 0) ≤ 1728 := fun _ => by split <;> omega
      have hShl : ∀ (e2 : Int) (rIdx : Nat) (ls0 : List (BitVec 32)),
          rIdx ≤ 1728 →
          (if e2 > 0 then FmtFp.shlLoop e2.toNat rIdx ls0 else (rIdx, ls0)).1 ≤ 1728 := by
        intro e2 rIdx ls0 hr
        by_cases hPos : e2 > 0
        · rw [ite_true_of hPos]; exact Nat.le_trans (shlLoop_aIdx_le _ _ _) hr
        · rw [ite_false_of hPos]; exact hr
      have hShr : ∀ (isF : Bool) (rIdx dCap : Nat) (e2 : Int) (st1 : Nat × List (BitVec 32)),
          st1.1 ≤ 1728 → -(2 ^ 31 : Int) - 29 ≤ e2 →
          (if e2 < 0 then FmtFp.shrLoop isF rIdx dCap (-e2).toNat st1.1 st1.2 else st1).1 ≤ 1728 + (2 ^ 31 + 30) := by
        intro isF rIdx dCap e2 st1 h1 h2
        by_cases hLt : e2 < 0
        · rw [ite_true_of hLt]
          have hs := shrLoop_aIdx_le isF rIdx dCap (-e2).toNat st1.1 st1.2
          omega
        · rw [ite_false_of hLt]; omega
      have hE2Lo : ∀ (c : Bool) (e0 : BitVec 32) (a b : BitVec 128),
          -(2 ^ 31 : Int) - 29 ≤
            (if c = true then (a, (if c = true then e0.toInt - 1 else e0.toInt) - 28)
              else (b, if c = true then e0.toInt - 1 else e0.toInt)).2 := by
        intro c e0 a b
        have he0 := BitVec.le_toInt e0
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hGoal : ∀ (rIdx : Nat) (st2 : Nat × List (BitVec 32)),
          rIdx ≤ 1728 → st2.1 ≤ 1728 + (2 ^ 31 + 30) → 9 * (rIdx + st2.1) + 8 < 2 ^ 36 := by
        intro _ _ _ _; omega
      exact hGoal _ _ (hR _) (hShr _ _ _ _ _ (hShl _ _ _ (hR _)) (hE2Lo _ _ _ _))

/-- Helper: `fmtFpDecBytes y 0#32 0xffffffff#32 0#32 0x67#32` (omitted precision `%g`) is identical
    to `fmtFpDecBytes y 0#32 6#32 0#32 0x67#32` (`%.6g`). -/
private theorem fmtFpDecBytes_g_default_eq_6 (y : BitVec 128) :
    FmtFp.fmtFpDecBytes y 0#32 0xffffffff#32 0#32 0x67#32 =
      FmtFp.fmtFpDecBytes y 0#32 6#32 0#32 0x67#32 := by
  unfold FmtFp.fmtFpDecBytes
  have hP0_1 : (if (0xffffffff#32 : BitVec 32).toInt < 0 then 6 else (0xffffffff#32 : BitVec 32).toInt.toNat) = 6 := by decide
  have hP0_6 : (if (6#32 : BitVec 32).toInt < 0 then 6 else (6#32 : BitVec 32).toInt.toNat) = 6 := by decide
  have hPnz_1 : (decide ((0xffffffff#32 : BitVec 32).toInt < 0) || decide ((0xffffffff#32 : BitVec 32).toInt ≠ 0)) = true := by decide
  have hPnz_6 : (decide ((6#32 : BitVec 32).toInt < 0) || decide ((6#32 : BitVec 32).toInt ≠ 0)) = true := by decide
  have hDCap_1 : (if (0xffffffff#32 : BitVec 32).toInt < 0 then 6 else (6 + 45) / 9 + 1) = 6 := by decide
  have hDCap_6 : (if (6#32 : BitVec 32).toInt < 0 then 6 else (6 + 45) / 9 + 1) = 6 := by decide
  dsimp only
  simp only [hP0_1, hP0_6, hPnz_1, hPnz_6, hDCap_1, hDCap_6]

/-- Output byte sequence of `zigSnprintfDecFpSpec` for a static decimal float directive `sp` and
    argument register `v0 : BitVec 128`. -/
@[expose] public def zigSnprintfDecFpOut (sp : FmtSpec) (v0 : BitVec 128) : List (BitVec 8) :=
  let wNat := match sp.width with | .fixed w => w | _ => 0
  let precOpt := match sp.prec with | .fixed p => some p | _ => none
  let arg : FmtArg := if sp.length == .L then .f128 v0 else .f64 (v0.truncate 64)
  fmtDirectiveBytes sp.flags wNat precOpt sp.length sp.conv arg

/-- Turnkey single-spec `snprintf(outBuf, bufCap, fmt, v0)` contract for any static decimal
    floating-point conversion directive (`%e`/`%E`/`%f`/`%F`/`%g`/`%G` with `double` for
    `none`/`l` or `long double` for `L`, arbitrary flags, static width `< 2^31`, and static
    precision `≤ 1000`). -/
@[expose] public def zigSnprintfDecFpSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (sp : FmtSpec) (v0 : BitVec 128) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.simd.v0 = v0 ∧
      bufCap < 2 ^ 64 ∧
      sp.conv.isDecFloat = true ∧
      sp.width ≠ .star ∧ sp.prec ≠ .star ∧
      FmtSpecSyntaxValid sp ∧
      (match sp.prec with | .fixed p => p ≤ 1000 | _ => True) ∧
      (sp.length = .none ∨ sp.length = .l ∨ sp.length = .L) ∧
      fmtAddr.toNat + (sp.toBytes ++ [0#8]).length ≤ 2 ^ 64 ∧
      sp.toBytes.length < 2 ^ 31⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq (sp.toBytes ++ [0#8])
  post := fun _ rb' =>
    let out := zigSnprintfDecFpOut sp v0
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq (sp.toBytes ++ [0#8])

#derive_abi_frames zigSnprintfDecFpSpec

public theorem zig_snprintf_dec_fp_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (sp : FmtSpec) (v0 : BitVec 128) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfDecFpSpec outBuf fmtAddr bufCap tail fmtDq sp v0) := by
  let argMem : FmtArgMem := if sp.length == .L then .f128 v0 else .f64 (v0.truncate 64)
  refine abiCallOk_weaken_frame
    (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq [] [.spec sp] [argMem])
    (fun _ => ⌜fmtItemsBytes [.spec sp] ([argMem].map FmtArgMem.toArg) = zigSnprintfDecFpOut sp v0⌝)
    (Nat.le_refl _)
    (zig_snprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq [] [.spec sp] [argMem])
    (fun rb => by
      dsimp only [zigSnprintfDecFpSpec, zigSnprintfFpSpec, ptsToU64List, fmtArgsMem]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hv0, hCap, hDec, hWNotStar, hPNotStar,
          hSyn, hPLe, hLenKind, hFmtVa, hFmtLen⟩ => ?_
      have hNotPct : sp.conv ≠ .percent := by
        intro h; rw [h] at hDec; cases hDec
      have hBeqPct : (sp.conv == .percent) = false := beq_false_of_ne hNotPct
      have hArgCnt : sp.argCount = 1 := by
        unfold FmtSpec.argCount
        cases hc : sp.conv <;> try (rw [hc] at hDec; cases hDec)
        all_goals cases hw : sp.width <;> cases hp : sp.prec <;> simp_all
      have hFmtBytes : fmtItemsFmtBytes [.spec sp] = sp.toBytes := by
        simp [fmtItemsFmtBytes, FmtItem.toFmtBytes]
      have hFmtBytesZ : fmtItemsFmtBytesZ [.spec sp] = sp.toBytes ++ [0#8] := by
        simp [fmtItemsFmtBytesZ, hFmtBytes]
      have hOutEq : fmtItemsBytes [.spec sp] ([argMem].map FmtArgMem.toArg) = zigSnprintfDecFpOut sp v0 := by
        have hArgTo : argMem.toArg = if sp.length == .L then .f128 v0 else .f64 (v0.truncate 64) := by
          dsimp only [argMem]; split <;> rfl
        simp only [zigSnprintfDecFpOut, fmtItemsBytes, fmtSpecConsume, hBeqPct, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, hArgTo, List.append_nil]
        cases hw : sp.width <;> cases hp : sp.prec <;>
          first | exact absurd hw hWNotStar | exact absurd hp hPNotStar | rfl
      have hOutLt : (fmtItemsBytes [.spec sp] ([argMem].map FmtArgMem.toArg)).length < 2 ^ 31 := by
        rw [hOutEq]
        have hWBound : (match sp.width with | .fixed w => w | _ => 0) < 2 ^ 31 := by
          unfold FmtSpecSyntaxValid at hSyn
          cases hc : sp.conv <;> try (rw [hc] at hDec; cases hDec)
          all_goals
            simp only [hc] at hSyn
            cases hw : sp.width with
            | none => decide
            | fixed w => simp [hw] at hSyn; exact hSyn.2.1
            | star => exact absurd hw hWNotStar
        have hWToNat : (BitVec.ofNat 32 (match sp.width with | .fixed w => w | _ => 0)).toNat < 2 ^ 31 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hWBound
        have hPToInt : (match (match sp.prec with | .fixed p => some p | _ => none) with
            | none => (0xffffffff#32 : BitVec 32) | some p => BitVec.ofNat 32 p).toInt ≤ 1000 := by
          cases hp : sp.prec with
          | none => decide
          | fixed p =>
            simp only [hp] at hPLe ⊢
            have : (BitVec.ofNat 32 p).toInt = (p : Int) := by
              unfold BitVec.toInt
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp [show ¬ (2 ^ 32 ≤ 2 * p) by omega]
            omega
          | star => exact absurd hp hPNotStar
        unfold zigSnprintfDecFpOut fmtDirectiveBytes
        cases hc : sp.conv <;> try (rw [hc] at hDec; cases hDec)
        all_goals exact fmtFpDecBytes_length_lt _ _ _ _ _ hWToNat hPToInt
      have hValid : FmtItemsFpValid [.spec sp] [argMem] := by
        refine ⟨?_, ⟨?_, trivial⟩, by simp [fmtItemsArgCount, FmtItem.argCount, hArgCnt], hOutLt⟩
        · intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; exact hSyn
        · unfold FmtSpecFpMemValid
          cases hc : sp.conv <;> try (rw [hc] at hDec; cases hDec)
          all_goals
            cases hw : sp.width <;> try exact absurd hw hWNotStar
            all_goals
              dsimp only [FmtSpecFpPrecMemValid]
              cases hp : sp.prec <;> try exact absurd hp hPNotStar
              all_goals
                unfold FmtConvFpValValid
                simp only [hc, FmtConv.isDecFloat, ↓reduceIte, Option.getD_none, Option.getD_some]
                refine ⟨by (try simp [hp] at hPLe); omega, ?_⟩
                rcases hLenKind with hL | hL | hL <;> simp [argMem, hL]
      have hArgs : SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
          rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
          [] [argMem] := by
        unfold SnprintfFpArgsMatch
        dsimp only [argMem]
        split
        · exact ⟨Or.inl (by simp), by simp [vaFpLdblVal, hv0], trivial⟩
        · exact ⟨Or.inl (by simp), by simp [vaFpDblVal, hv0], trivial⟩
      have hArgMemEmp : argMem.mem = emp := by dsimp only [argMem]; split <;> rfl
      rw [hFmtBytesZ, hFmtBytes, hArgMemEmp]
      have hPrePure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsFpValid [.spec sp] [argMem] ∧
          SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
            rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            [] [argMem] ∧
          fmtAddr.toNat + (sp.toBytes ++ [0#8]).length ≤ 2 ^ 64 ∧ sp.toBytes.length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, hFmtLen⟩
      refine Entails.trans (pure_sepConj_intro_left hPrePure
        (pure_sepConj_intro_left hOutEq (Entails.refl _))) ?_
      sep_perm)
    (fun _ rb' => by
      dsimp only [zigSnprintfDecFpSpec, zigSnprintfFpSpec, ptsToU64List, fmtArgsMem]
      have hArgMemEmp : argMem.mem = emp := by dsimp only [argMem]; split <;> rfl
      have hFmtBytesZ : fmtItemsFmtBytesZ [.spec sp] = sp.toBytes ++ [0#8] := by
        simp [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes]
      rw [hFmtBytesZ, hArgMemEmp]
      generalize fmtItemsBytes [.spec sp]
        ([if (sp.length == .L) = true then FmtArgMem.f128 v0 else FmtArgMem.f64 (v0.truncate 64)].map FmtArgMem.toArg) = out1
      generalize zigSnprintfDecFpOut sp v0 = out2
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜out1 = out2⌝ ∗
        (⌜rb'.x0 = BitVec.ofNat 64 out1.length⌝ ∗
         SnOutPost outBuf bufCap tail out1 ∗
         ptsTo fmtAddr fmtDq (sp.toBytes ++ [0#8]) ∗ emp ∗ (emp ∗ emp))) ?_
      refine pure_sepConj_elim_left fun hEq => ?_
      subst hEq; sep_perm)

/-- Turnkey `snprintf(outBuf, bufCap, "%g", d)` contract for ANY IEEE-754 `double` `d : BitVec 64`
    (finite, `±0`, subnormal, `±inf`, `NaN`). -/
@[expose] public def zigSnprintfGSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (d : BitVec 64) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.simd.v0.truncate 64 = d ∧
      bufCap < 2 ^ 64 ∧ fmtAddr.toNat + 3 ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x67#8, 0#8]
  post := fun _ rb' =>
    let out := FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 0xffffffff#32 0#32 0x67#32
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x67#8, 0#8]

#derive_abi_frames zigSnprintfGSpec

/-- The bytes emitted by `zigSnprintfGSpec` equal `FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt 6`. -/
public theorem zigSnprintfGSpec_out_eq_ieee (d : BitVec 64) :
    FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 0xffffffff#32 0#32 0x67#32 =
      FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt 6 := by
  rw [fmtFpDecBytes_g_default_eq_6]
  exact FmtFp.fmtFpDecBytes_g_f64 d 6 (by decide) (by decide)

/-- The bytes emitted by `zigSnprintfGSpec` contain no NUL (`0#8`) byte. -/
public theorem zigSnprintfGSpec_no_nul (d : BitVec 64) :
    (0#8 : BitVec 8) ∉ FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 0xffffffff#32 0#32 0x67#32 :=
  FmtFp.fmtFpDecBytes_no_nul _ _ _ _ _ (by decide)

public theorem zig_snprintf_g_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfGSpec outBuf fmtAddr bufCap tail fmtDq d) := by
  let items : List FmtItem := [.spec { conv := .g }]
  let mems : List FmtArgMem := [.f64 d]
  have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) =
      FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 0xffffffff#32 0#32 0x67#32 := by
    simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, FmtArgMem.toArg,
      FmtArg.asF128, FmtFlags.toMask, FmtConv.toByte]
  refine abiCallOk_weaken_frame
    (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun _ => emp) (Nat.le_refl _)
    (zig_snprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun rb => by
      dsimp only [zigSnprintfGSpec, zigSnprintfFpSpec, items, mems, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hv0, hCap, hFmtVa⟩ => ?_
      have hValid : FmtItemsFpValid items mems := by
        refine ⟨?_, ⟨⟨by decide, trivial⟩, trivial⟩, rfl, ?_⟩
        · intro it hit; simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
        · rw [hOut]; exact fmtFpDecBytes_length_lt _ _ _ _ _ (by decide) (by decide)
      have hArgs : SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
          rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
          [] mems :=
        ⟨Or.inl (by simp), by simp [vaFpDblVal, hv0], trivial⟩
      have hFmtEq : fmtItemsFmtBytesZ items = [0x25#8, 0x67#8, 0#8] := rfl
      rw [hFmtEq]
      have hPrePure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsFpValid items mems ∧
          SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
            rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            [] mems ∧
          fmtAddr.toNat + [0x25#8, 0x67#8, 0#8].length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
      refine Entails.trans (pure_sepConj_intro_left hPrePure (Entails.refl _)) ?_
      sep_perm)
    (fun _ _ => by
      dsimp only [zigSnprintfGSpec, zigSnprintfFpSpec, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      rw [hOut]; dsimp only [items, mems]; sep_perm)

public theorem zig_snprintf_g_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfGSpec outBuf fmtAddr bufCap tail fmtDq d) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_g_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq d

/-- Turnkey `snprintf(outBuf, bufCap, "%.*g", prec, d)` contract for ANY IEEE-754 `double`
    `d : BitVec 64` and dynamic precision `0 ≤ prec ≤ 1000`. -/
@[expose] public def zigSnprintfStarGSpec (outBuf fmtAddr : BitVec 64) (bufCap prec : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (d : BitVec 64) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 prec ∧ rb.simd.v0.truncate 64 = d ∧
      prec ≤ 1000 ∧ bufCap < 2 ^ 64 ∧ fmtAddr.toNat + 5 ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8]
  post := fun _ rb' =>
    let out := FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8]

#derive_abi_frames zigSnprintfStarGSpec

/-- For `1 ≤ prec ≤ 17`, the bytes emitted by `zigSnprintfStarGSpec` equal
    `FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt prec`. -/
public theorem zigSnprintfStarGSpec_out_eq_ieee (d : BitVec 64) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp17 : prec ≤ 17) :
    FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt prec :=
  FmtFp.fmtFpDecBytes_g_f64 d prec hp1 hp17

public theorem zig_snprintf_star_g_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap prec : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfStarGSpec outBuf fmtAddr bufCap prec tail fmtDq d) := by
  let items : List FmtItem := [.spec { prec := .star, conv := .g }]
  refine abiCallOk_weaken_ex (α := BitVec 64)
    (fun x3 => zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq [] items [.int x3, .f64 d])
    (fun _ => Nat.le_refl _)
    (fun x3 => zig_snprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq [] items [.int x3, .f64 d]) ?_
  intro rb
  dsimp only [zigSnprintfStarGSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hv0, hPrecLe, hCap, hFmtVa⟩ => ?_
  have hMsb : (rb.x3.truncate 32).msb = false := by
    rw [hx3, BitVec.msb_eq_decide]
    have hlt : (BitVec.ofNat 32 prec).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp; omega
  have hToNat : (rb.x3.truncate 32).toNat = prec := by
    rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hToInt : (rb.x3.truncate 32).toInt = (prec : Int) := by
    unfold BitVec.toInt; rw [hToNat]; simp [show ¬ (2 ^ 32 ≤ 2 * prec) by omega]
  have hOut : fmtItemsBytes items ([FmtArgMem.int rb.x3, FmtArgMem.f64 d].map FmtArgMem.toArg) =
      FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 := by
    simp only [items, fmtItemsBytes, fmtSpecConsume, show (FmtConv.g == FmtConv.percent) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, FmtArgMem.toArg, FmtArg.asInt64,
      List.headD_cons, List.tail_cons, List.append_nil, hToInt, show ¬ ((prec : Int) < 0) by omega,
      Int.toNat_natCast]
    rfl
  have hOutLt : (fmtItemsBytes items ([FmtArgMem.int rb.x3, FmtArgMem.f64 d].map FmtArgMem.toArg)).length < 2 ^ 31 := by
    rw [hOut]
    exact fmtFpDecBytes_length_lt _ _ _ _ _ (by decide) (by rw [← hx3, hToInt]; omega)
  have hValid : FmtItemsFpValid items [.int rb.x3, .f64 d] := by
    refine ⟨?_, ⟨?_, trivial⟩, rfl, hOutLt⟩
    · intro it hit; simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
    · simp only [FmtSpecFpMemValid, FmtSpecFpPrecMemValid, FmtConvFpValValid, hMsb, hToNat,
        Bool.false_eq_true, ↓reduceIte, FmtConv.isDecFloat, Option.getD_some]
      exact ⟨hPrecLe, trivial⟩
  have hArgs : SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
      [] [.int rb.x3, .f64 d] :=
    ⟨Or.inl (by simp), rfl, Or.inl (by simp), by simp [vaFpDblVal, hv0], trivial⟩
  refine Entails.trans ?_ (sepExists_intro _ rb.x3)
  dsimp only [zigSnprintfFpSpec, items, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
  have hFmtEq : fmtItemsFmtBytesZ [.spec { prec := .star, conv := .g }] =
      [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8] := rfl
  rw [hFmtEq]
  have hPrePure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ bufCap < 2 ^ 64 ∧
      FmtItemsFpValid [.spec { prec := .star, conv := .g }] [.int rb.x3, .f64 d] ∧
      SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
        rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
        [] [.int rb.x3, .f64 d] ∧
      fmtAddr.toNat + [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8].length ≤ 2 ^ 64 ∧
      (fmtItemsFmtBytes [.spec { prec := .star, conv := .g }]).length < 2 ^ 31 :=
    ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
  refine Entails.trans (pure_sepConj_intro_left hPrePure (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧ bufCap < 2 ^ 64 ∧
       FmtItemsFpValid [.spec { prec := .star, conv := .g }] [.int rb.x3, .f64 d] ∧
       SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
         rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
         [] [.int rb.x3, .f64 d] ∧
       fmtAddr.toNat + [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8].length ≤ 2 ^ 64 ∧
       (fmtItemsFmtBytes [.spec { prec := .star, conv := .g }]).length < 2 ^ 31⌝ ∗
     SnOutPre outBuf bufCap tail ∗
     ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x2a#8, 0x67#8, 0#8] ∗ emp ∗ (emp ∗ emp ∗ emp)) ∗ emp) ?_
  refine sepConj_mono (Entails.refl _) (sepForall_intro fun rb' => sepImp_intro ?_)
  rw [hOut]; sep_perm

public theorem zig_snprintf_star_g_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap prec : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfStarGSpec outBuf fmtAddr bufCap prec tail fmtDq d) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_star_g_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap prec tail fmtDq d

/-- Turnkey `snprintf(outBuf, bufCap, "%.17g", d)` contract for ANY IEEE-754 `double`
    `d : BitVec 64`, emitting `FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt 17` directly. -/
@[expose] public def zigSnprintfG17Spec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) (d : BitVec 64) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.simd.v0.truncate 64 = d ∧
      bufCap < 2 ^ 64 ∧ fmtAddr.toNat + 6 ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x31#8, 0x37#8, 0x67#8, 0#8]
  post := fun _ rb' =>
    let out := FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt 17
    ⌜rb'.x0 = BitVec.ofNat 64 out.length⌝ ∗
    SnOutPost outBuf bufCap tail out ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x2e#8, 0x31#8, 0x37#8, 0x67#8, 0#8]

#derive_abi_frames zigSnprintfG17Spec

public theorem zig_snprintf_g17_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfG17Spec outBuf fmtAddr bufCap tail fmtDq d) := by
  let items : List FmtItem := [.spec { prec := .fixed 17, conv := .g }]
  let mems : List FmtArgMem := [.f64 d]
  have hOutRaw : fmtItemsBytes items (mems.map FmtArgMem.toArg) =
      FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 d) 0#32 17#32 0#32 0x67#32 := by
    simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, FmtArgMem.toArg,
      FmtArg.asF128, FmtFlags.toMask, FmtConv.toByte]
  have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) =
      FmtFp.fmtIeeeAtPrec d.toNat FmtFp.f64Fmt 17 := by
    rw [hOutRaw]
    exact FmtFp.fmtFpDecBytes_g_f64 d 17 (by decide) (by decide)
  refine abiCallOk_weaken_frame
    (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun _ => emp) (Nat.le_refl _)
    (zig_snprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun rb => by
      dsimp only [zigSnprintfG17Spec, zigSnprintfFpSpec, items, mems, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hv0, hCap, hFmtVa⟩ => ?_
      have hValid : FmtItemsFpValid items mems := by
        refine ⟨?_, ⟨⟨by decide, trivial⟩, trivial⟩, rfl, ?_⟩
        · intro it hit; simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
        · rw [hOutRaw]; exact fmtFpDecBytes_length_lt _ _ _ _ _ (by decide) (by decide)
      have hArgs : SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
          rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
          [] mems :=
        ⟨Or.inl (by simp), by simp [vaFpDblVal, hv0], trivial⟩
      have hFmtEq : fmtItemsFmtBytesZ items = [0x25#8, 0x2e#8, 0x31#8, 0x37#8, 0x67#8, 0#8] := rfl
      rw [hFmtEq]
      have hPrePure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsFpValid items mems ∧
          SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
            rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            [] mems ∧
          fmtAddr.toNat + [0x25#8, 0x2e#8, 0x31#8, 0x37#8, 0x67#8, 0#8].length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
      refine Entails.trans (pure_sepConj_intro_left hPrePure (Entails.refl _)) ?_
      sep_perm)
    (fun _ _ => by
      dsimp only [zigSnprintfG17Spec, zigSnprintfFpSpec, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      rw [hOut]; dsimp only [items, mems]; sep_perm)

public theorem zig_snprintf_g17_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (d : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfG17Spec outBuf fmtAddr bufCap tail fmtDq d) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_g17_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq d

/-- Turnkey `snprintf(outBuf, bufCap, "%#.0f", 1.0)` contract emitting `FmtFp.bytesOfAscii "1."`
    (`[0x31#8, 0x2e#8]`, writing `"1.\0"` whenever `bufCap ≥ 3`). -/
@[expose] public def zigSnprintfAltF0OneSpec (outBuf fmtAddr : BitVec 64) (bufCap : Nat)
    (tail : Option (List (BitVec 8))) (fmtDq : Dfrac) : AbiSpec where
  stackNeed := zigSnprintfStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
      rb.simd.v0.truncate 64 = 0x3ff0000000000000#64 ∧
      bufCap < 2 ^ 64 ∧ fmtAddr.toNat + 6 ≤ 2 ^ 64⌝ ∗
    SnOutPre outBuf bufCap tail ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x23#8, 0x2e#8, 0x30#8, 0x66#8, 0#8]
  post := fun _ rb' =>
    ⌜rb'.x0 = 2#64⌝ ∗
    SnOutPost outBuf bufCap tail (FmtFp.bytesOfAscii "1.") ∗
    ptsTo fmtAddr fmtDq [0x25#8, 0x23#8, 0x2e#8, 0x30#8, 0x66#8, 0#8]

#derive_abi_frames zigSnprintfAltF0OneSpec

public theorem zig_snprintf_alt_f0_one_full_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hFloatRo : ctx ⊢ ZigSnprintfFloatRodataCtx pl)
    (hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr pl))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfAltF0OneSpec outBuf fmtAddr bufCap tail fmtDq) := by
  let items : List FmtItem := [.spec { flags := { altForm := true }, prec := .fixed 0, conv := .f }]
  let mems : List FmtArgMem := [.f64 0x3ff0000000000000#64]
  have hOut : fmtItemsBytes items (mems.map FmtArgMem.toArg) = FmtFp.bytesOfAscii "1." := by
    have hRaw : fmtItemsBytes items (mems.map FmtArgMem.toArg) =
        FmtFp.fmtFpDecBytes (FmtFp.f64ToF128 0x3ff0000000000000#64) 0#32 0#32 FmtFp.flAltForm 0x66#32 := by
      simp [items, mems, fmtItemsBytes, fmtSpecConsume, fmtDirectiveBytes, FmtArgMem.toArg,
        FmtArg.asF128, FmtFlags.toMask, FmtConv.toByte, FmtFp.flAltForm]
    rw [hRaw]
    exact FmtFp.fmtFpDecBytes_alt_f0_one
  refine abiCallOk_weaken_frame
    (zigSnprintfFpSpec outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun _ => emp) (Nat.le_refl _)
    (zig_snprintf_fp_full_ok hpl hctx hFloatRo hF128 hMemset hMemcpy hStrnlen
      outBuf fmtAddr bufCap tail fmtDq [] items mems)
    (fun rb => by
      dsimp only [zigSnprintfAltF0OneSpec, zigSnprintfFpSpec, items, mems, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hv0, hCap, hFmtVa⟩ => ?_
      have hValid : FmtItemsFpValid items mems := by
        refine ⟨?_, ⟨⟨by decide, trivial⟩, trivial⟩, rfl, ?_⟩
        · intro it hit; simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; simp [FmtItemSyntaxValid, FmtSpecSyntaxValid]
        · rw [hOut]; decide
      have hArgs : SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
          rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
          [] mems :=
        ⟨Or.inl (by simp), by simp [vaFpDblVal, hv0], trivial⟩
      have hFmtEq : fmtItemsFmtBytesZ items = [0x25#8, 0x23#8, 0x2e#8, 0x30#8, 0x66#8, 0#8] := rfl
      rw [hFmtEq]
      have hPrePure : rb.x0 = outBuf ∧ rb.x1 = BitVec.ofNat 64 bufCap ∧ rb.x2 = fmtAddr ∧
          bufCap < 2 ^ 64 ∧ FmtItemsFpValid items mems ∧
          SnprintfFpArgsMatch rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
            rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            [] mems ∧
          fmtAddr.toNat + [0x25#8, 0x23#8, 0x2e#8, 0x30#8, 0x66#8, 0#8].length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31 :=
        ⟨hx0, hx1, hx2, hCap, hValid, hArgs, hFmtVa, by decide⟩
      refine Entails.trans (pure_sepConj_intro_left hPrePure (Entails.refl _)) ?_
      sep_perm)
    (fun _ _ => by
      dsimp only [zigSnprintfAltF0OneSpec, zigSnprintfFpSpec, ptsToU64List, fmtArgsMem, FmtArgMem.mem]
      rw [hOut]; dsimp only [items, mems]
      rw [show BitVec.ofNat 64 (FmtFp.bytesOfAscii "1.").length = 2#64 from by decide]
      sep_perm)

public theorem zig_snprintf_alt_f0_one_bundle_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfAltF0OneSpec outBuf fmtAddr bufCap tail fmtDq) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_alt_f0_one_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq

public theorem zig_snprintf_dec_fp_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {b : ZigSnprintfFpAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : ZigSnprintfFpBundlePlacement b pl)
    (hctx : ctx ⊢ ZigSnprintfFpBundleCtx b pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (outBuf fmtAddr : BitVec 64) (bufCap : Nat) (tail : Option (List (BitVec 8)))
    (fmtDq : Dfrac) (sp : FmtSpec) (v0 : BitVec 128) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx
      (zigSnprintfDecFpSpec outBuf fmtAddr bufCap tail fmtDq sp v0) := by
  have hm := hMatch
  unfold ZigSnprintfFpAtomBundle.matches at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨hBaseM, hFloatM⟩, hF128M⟩ := hm
  have hF128 : PrintfCoreF128Callees onExit ctx (printfCoreSymAddr (remapAtomPlacement b.base.idMap pl)) :=
    printfCoreF128Callees_remap
      (printfCoreF128Callees_of_bundle hF128M hpl.f128_syms hpl.f128_veneersNone
        (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm)))
  exact zig_snprintf_dec_fp_full_ok hpl.toZigSnprintfBundlePlacement.toCanonical
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfCtx_of_bundle hBaseM))
    (Entails.trans (Entails.trans hctx (by unfold ZigSnprintfFpBundleCtx; sep_perm))
      (zigSnprintfFloatRodataCtx_of_bundle_with hFloatM))
    hF128 hMemset hMemcpy hStrnlen outBuf fmtAddr bufCap tail fmtDq sp v0

end VerifiedLibraries.Musl.Snprintf.Zig
