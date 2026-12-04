/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout

/-!
# Error Path (`0x1ec..0x250 -> 0x34c..0x350`) of `<OutgoingTripleRatchet>::encrypt::<Coins>` (`Cli.SpqrSendEncryptErr`)

Proves the SPQR `send` error-formatting path (`otr_encrypt_err_step`) of `otrEncryptCoinsAtom`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncryptErr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs Reaches
  CodeAtomLoaded StackBelow regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_intro_left sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own SignalMessageResultOwn
)
open LibsignalBinary.Generated.Cli (
  str1_1_off567Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  otrEncryptCoinsAtom spqrErrorFmtSym CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  SimdCalleeSavedPreserved simdCalleeSavedPreserved_refl
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_finish
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  reaches_materialize_pull
  SpqrErrorRest spqrErrorOwn_to_chunks spqrErrorOwn_of_chunks spqrErrorOwn_to_raw24
  signalMessageResultOwn_error_invalidState
)

attribute [local irreducible] SimdCalleeSavedPreserved

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem reaches_unpack_spqrError {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ c0 c1 : List (BitVec 8), c0.length = 16 → c1.length = 8 →
      Reaches onExit pc
        (ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗
          SpqrErrorRest err (c0 ++ c1) ∗ R)
        post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (spqrErrorOwn_to_chunks ptr err))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun c0 => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun c1 => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨hc0, hc1⟩ => hk c0 c1 hc0 hc1

private theorem reaches_spqrError_to_raw24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = 24 →
      Reaches onExit pc (ptsTo ptr .full bs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (spqrErrorOwn_to_raw24 ptr err))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun bs => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hbs => hk bs hbs

/-- Steps the SPQR `send` error handler (`0x1ec..0x250 -> 0x34c -> 0x350`), formatting
`"post-quantum ratchet send error: {e}"` via `alloc::fmt::format::format_inner`, writing
`SignalProtocolError::InvalidState("encrypt", fmtBytes)` into `sretPtr`, and collapsing the
`544`-byte scratch frame `[sp1 - 544 .. sp1)` back into `StackBelow sp1 (remStack + 544)`. -/
theorem otr_encrypt_err_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (rb : MachineRegs)
    (sp1 sretPtr remoteAddrPtr : BitVec 64)
    (err : Error) (tail40 : List (BitVec 8))
    (pa1 sa1 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0)
    (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem : B.fmtInnerStack ≤ remStack)
    (hrb_sp : rb.sp = sp1 - 544#64)
    (hrb_x29 : rb.x29 = sp1)
    (hrb_x19 : rb.x19 = sretPtr)
    (hrb_x23 : rb.x23 = (sp1 - 544#64) + 0xe8#64)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (htail40 : tail40.length = 40)
    (hpa1 : B.fmtInnerPhys ≤ pa1)
    (hsa1 : B.fmtInnerSlots ≤ sa1)
    (hfmt_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) :
    let sp := sp1 - 544#64
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x1ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit sp 0x50 ∗
        ptsToU64 (sp + 0x50#64) .full remoteAddrPtr ∗
        ptsToUninit (sp + 0x58#64) 0x90 ∗
        ptsToU64 (sp + 0xe8#64) .full vecNoneNicheWord ∗
        SpqrErrorOwn (sp + 0xf0#64) .full err ∗
        ptsTo (sp + 0x108#64) .full tail40 ∗
        ptsToUninit (sp + 0x130#64) 0xf0 ∗
        ptsToUninit sretPtr 120 ∗
        m.Heap pa1 sa1)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64⌝ ∗
        ∃ₛ rb2 : MachineRegs, ∃ₛ pa2 sa2 : Nat,
          ⌜rb2.sp = sp1 ∧
            SimdCalleeSavedPreserved rb rb2 ∧
            pa1 - B.fmtInnerPhys ≤ pa2 ∧
            sa1 - B.fmtInnerSlots ≤ sa2⌝ ∗
          regsOwn rb2 ∗
          StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.error .invalidState) ∗
          m.Heap pa2 sa2) := by
  dsimp only
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x23 := (sp1 - 544#64) + 0xe8#64 } := by
    cases rb; dsimp only at hrb_sp hrb_x29 hrb_x19 hrb_x23 ⊢; subst_vars; rfl
  rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven220 := hpl.no_veneers otrEncryptCoinsAtom.id 0x220
  refine reaches_unpack_spqrError ((sp1 - 544#64) + 0xf0#64) err (by sep_frame; exact Entails.rfl) ?_
  intro c0 c1 hc0 hc1
  sym_steps to 0x220
  have hc0_w : leBytes128 (word128OfBytesLE c0 0) = c0 := leBytes128_word128_exact hc0
  have hc1_w : leBytes64 (word64OfBytesLE c1 0) = c1 := leBytes64_word64_exact hc1
  have hargs_addr : sp1 - 0xc0#64 = (sp1 - 544#64) + 0x160#64 := by bv_omega
  have hc0_16 : (sp1 - 544#64) + 0xc0#64 = ((sp1 - 544#64) + 0xb0#64) + 16#64 := by bv_omega
  have herr_pack :
      (ptsTo ((sp1 - 544#64) + 0xb0#64) .full c0 ∗
        ptsTo (((sp1 - 544#64) + 0xb0#64) + 16#64) .full c1 ∗
        SpqrErrorRest err (c0 ++ c1)) ⊢
      SpqrErrorOwn ((sp1 - 544#64) + 0xb0#64) .full err :=
    spqrErrorOwn_of_chunks ((sp1 - 544#64) + 0xb0#64) err c0 c1 (by bv_omega) hc0 hc1
  refine Reaches.mono_pre (by
    rw [hc0_w, hc1_w, hargs_addr, hc0_16]
    sep_rw [herr_pack]
    exact Entails.rfl) ?_
  sym_call (hext.fmt_inner_err_ok
    (pl.atomAddr str1_1_off567Atom.id) ((sp1 - 544#64) + 0x160#64)
    ((sp1 - 544#64) + 0xb0#64) ((sp1 - 544#64) + 0x60#64)
    .full err pa1 sa1 rfl (by cases err with | invalidParams _ => exact hfmt_bnd | _ => trivial))
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb) hcs
  sym_open_inv [RustVecU8Own] as ⟨fmtBytes, pa2, sa2, fmtCap, fmtPtr⟩
  refine reaches_spqrError_to_raw24 ((sp1 - 544#64) + 0xb0#64) err (by sep_frame; exact Entails.rfl) ?_
  intro errBs herrBs
  have h60_merge :
      (ptsToU64 ((sp1 - 544#64) + 0x60#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (((sp1 - 544#64) + 0x60#64) + 8#64) .full fmtPtr) =
      ptsTo ((sp1 - 544#64) + 0x60#64) .full
        (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr) := by
    have h := ptsTo_append (addr := (sp1 - 544#64) + 0x60#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 fmtCap)) (bs2 := leBytes64 fmtPtr) (by simp)
    rw [show (leBytes64 (BitVec.ofNat 64 fmtCap)).length = 8 by simp] at h
    exact h.symm
  have h70_addr : ((sp1 - 544#64) + 0x60#64) + 16#64 = (sp1 - 544#64) + 0x70#64 := by bv_omega
  refine Reaches.mono_pre (by rw [h70_addr]; sep_rw [h60_merge]; exact Entails.rfl) ?_
  sym_steps to 0x350
  sym_stack_free
  refine reaches_materialize_pull (sretPtr + 0x38#64) 64 (by sep_frame; exact Entails.rfl) ?_
  intro tail64 htail64
  sym_bind_regs rb2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  let encPtr := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id
  let tail16 := leBytes64 encPtr ++ leBytes64 7#64
  have hs0 : ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 0x8000000000000001#64) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU64 (sretPtr + 8#64) .full 0x8000000000000001#64) := by
    have h := ptsTo_append (addr := sretPtr) (dq := .full)
      (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 0x8000000000000001#64) (by simp)
    rwa [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at h
  have hs10 : ptsTo (sretPtr + 0x10#64) .full
      (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr) =
      (ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (sretPtr + 0x18#64) .full fmtPtr) := by
    have h := ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 fmtCap)) (bs2 := leBytes64 fmtPtr) (by simp)
    rwa [show (leBytes64 (BitVec.ofNat 64 fmtCap)).length = 8 by simp,
      show (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 by bv_omega] at h
  have hs20 : ptsTo (sretPtr + 0x20#64) .full
      (leBytes64 (BitVec.ofNat 64 fmtBytes.length) ++ leBytes64 encPtr) =
      (ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        ptsToU64 (sretPtr + 0x28#64) .full encPtr) := by
    have h := ptsTo_append (addr := sretPtr + 0x20#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 fmtBytes.length)) (bs2 := leBytes64 encPtr) (by simp)
    rwa [show (leBytes64 (BitVec.ofNat 64 fmtBytes.length)).length = 8 by simp,
      show (sretPtr + 0x20#64) + 8#64 = sretPtr + 0x28#64 by bv_omega] at h
  have hs28 : (ptsToU64 (sretPtr + 0x28#64) .full encPtr ∗
      ptsToU64 (sretPtr + 0x30#64) .full 7#64) =
      ptsTo (sretPtr + 0x28#64) .full tail16 := by
    have h := ptsTo_append (addr := sretPtr + 0x28#64) (dq := .full)
      (bs1 := leBytes64 encPtr) (bs2 := leBytes64 7#64) (by simp)
    rw [show (leBytes64 encPtr).length = 8 by simp,
      show (sretPtr + 0x28#64) + 8#64 = sretPtr + 0x30#64 by bv_omega] at h
    exact h.symm
  have hfmtOwn :
      (ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (sretPtr + 0x18#64) .full fmtPtr ∗
        ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        (if fmtCap = 0 then emp
         else ptsTo fmtPtr .full fmtBytes ∗
           ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
           m.Block fmtPtr fmtCap)) ⊢
      RustVecU8Own m.Block (sretPtr + 0x10#64) .full fmtBytes := by
    unfold RustVecU8Own
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ fmtCap)
    refine Entails.trans ?_ (sepExists_intro _ fmtPtr)
    rw [show (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 by bv_omega,
      show (sretPtr + 0x10#64) + 16#64 = sretPtr + 0x20#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨by bv_omega, ‹_›, ‹_›, ‹_›, ‹_›⟩ Entails.rfl
  have herrRes := signalMessageResultOwn_error_invalidState m.Block sretPtr fmtBytes tail16 tail64
    hsret_bnd (by simp [tail16]) htail64
  refine Entails.trans ?_ (sepExists_intro _ rb2)
  refine Entails.trans ?_ (sepExists_intro _ pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa2)
  dsimp only [vecNoneNicheWord] at hs0
  simp only [↓reduceIte]
  rw [Carbon.Pure.leBytes128_append fmtPtr (BitVec.ofNat 64 fmtCap),
    show BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 from rfl]
  sep_rw [hs0, hs10, hs20, hs28, hfmtOwn, herrRes]
  refine pure_sepConj_intro_left
    ⟨rfl, by rw [← hrb_eq]; exact simdCalleeSavedPreserved_finish rb2 hsimd1,
      by omega, by omega⟩ ?_
  sep_cancel

end LibsignalBinary.Proofs.Cli.SpqrSendEncryptErr
