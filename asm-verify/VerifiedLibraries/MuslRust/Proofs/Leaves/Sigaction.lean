/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper
import VerifiedLibraries.MuslRust.Generated.SysvSignalDecomp
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# `signal`, `__sysv_signal`, and `bsd_signal` (`VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction`)

Top-level umbrella module for musl signal handling (`MuslSigactionGlobals` +
`MuslSigactionGlobalsInv_init` + `muslSigactionGlobals_init`, `@[fn_spec "__libc_sigaction"]`,
`@[fn_spec "__get_handler_set"]`, `@[fn_spec "sigaction"]`, and `@[fn_spec "__sigaction"]`),
and proof of `sysv_signalAtom` (`@[fn_spec "signal"]`, `@[fn_spec "__sysv_signal"]`, and
`@[fn_spec "bsd_signal"]`, `92` bytes, `stackNeed := 544`, covering `signal(SIGPIPE, SIG_IGN)`
in `reset_sigpipe` as well as `SIG_DFL` and `SIGSEGV`/`SIGBUS` handlers).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SysvSignalDecomp

/-! ## `signal`, `__sysv_signal`, and `bsd_signal` (`sysv_signalAtom`, `stackNeed := 544`) -/

/-- Persistent code context required by `signal` / `__sysv_signal` / `bsd_signal`. -/
@[expose] def signalCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded sysv_signalAtom pl ∗ sigactionCodeCtx pl

instance instSepPersistentSignalCodeCtx (pl : LinkPlacement) :
    SepPersistent (signalCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `signal(signum, handler)` (`stackNeed := 544`), returning the previous
    disposition `(acts (rb.x0.truncate 32)).handler` in `x0` and updating `sigActionsOwn`.
    Covers `signal(SIGPIPE, SIG_IGN)` (`reset_sigpipe`), `SIG_DFL`, and `SIGSEGV`/`SIGBUS` handlers. -/
@[expose] def signalSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 544
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧
      (rb.x1 = SIG_DFL ∨
       rb.x1 = SIG_IGN ∨
       rb.x0.truncate 32 = LINUX_SIGSEGV ∨
       rb.x0.truncate 32 = LINUX_SIGBUS)⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
  post := fun rb rb' =>
    ⌜rb'.x0 = (acts (rb.x0.truncate 32)).handler⌝ ∗
    (∃ₛ newSa : SigAction,
      sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]

#derive_abi_frames signalSpec

private def signalZero16 : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 0#64
private def signalTail12 : List (BitVec 8) := leBytes32 0#32 ++ leBytes64 0#64

private def signalActBytes (handler : BitVec 64) : List (BitVec 8) :=
  leBytes64 handler ++
    (signalZero16 ++ (signalZero16 ++ (signalZero16 ++ (signalZero16 ++
      (signalZero16 ++ (signalZero16 ++ (signalZero16 ++ (signalZero16 ++
        (leBytes32 0x10000000#32 ++ signalTail12)))))))))

@[simp] private theorem length_signalActBytes (handler : BitVec 64) :
    (signalActBytes handler).length = 152 := by
  unfold signalActBytes
  have h64 : (leBytes64 handler).length = 8 := rfl
  have h16 : signalZero16.length = 16 := rfl
  have h4 : (leBytes32 0x10000000#32).length = 4 := rfl
  have h12 : signalTail12.length = 12 := rfl
  simp only [List.length_append, h64, h16, h4, h12]

private theorem ValidMuslSigactionSet.of_signal {signum : BitVec 32} {handler : BitVec 64}
    (hsig : ValidMuslSignum signum)
    (hdisp : handler = SIG_DFL ∨ handler = SIG_IGN ∨
      signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS) :
    ValidMuslSigactionSet signum (signalActBytes handler) := by
  refine ⟨length_signalActBytes handler, hsig, ?_⟩
  have hw0 : word64OfBytesLE (signalActBytes handler) 0 = handler := by
    unfold signalActBytes
    exact word64OfBytesLE_append_leBytes64_zero handler _
  rw [hw0]
  exact hdisp

private theorem merge_signal_act (sp' handler : BitVec 64) :
    (ptsTo (sp' + 168#64) .full (leBytes64 handler) ∗
     ptsTo (sp' + 176#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 192#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 208#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 224#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 240#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 256#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 272#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 304#64) .full (leBytes32 0x10000000#32) ∗
     ptsTo (sp' + 308#64) .full (leBytes32 0#32 ++ leBytes64 0#64)) =
      ptsTo (sp' + 168#64) .full (signalActBytes handler) := by
  symm
  unfold signalActBytes
  have h64 : (leBytes64 handler).length = 8 := rfl
  have h16 : signalZero16.length = 16 := rfl
  have h4 : (leBytes32 0x10000000#32).length = 4 := rfl
  have h12 : signalTail12.length = 12 := rfl
  have hz_def : signalZero16 = leBytes64 0#64 ++ leBytes64 0#64 := rfl
  have ht_def : signalTail12 = leBytes32 0#32 ++ leBytes64 0#64 := rfl
  -- Split the 11 top-level chunks without splitting `signalZero16` or `signalTail12`:
  rw [ptsTo_append (by simp only [List.length_append, h64, h16, h4, h12]; decide), h64]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [h4, h12]; decide), h4]
  rw [hz_def, ht_def]
  simp only [BitVec.add_assoc]
  rfl

attribute [local irreducible] signalActBytes

/-! ### V5 `MidProg` WP Proof Helpers for `sysvSignal_l2` -/

private abbrev cc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private abbrev cc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false

private def sigactionSetOldUninitV5Spec (pl : LinkPlacement)
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [signum, actPtr, oldPtr] =>
          ⌜actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧
            oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧
            ValidMuslSigactionSet (signum.truncate 32) actBs⌝ ∗
          sigActionsOwn acts ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo actPtr .full actBs ∗
          ptsToUninit oldPtr 16 ∗
          ptsToUninit (oldPtr + 0x88#64) 4
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [signum, actPtr, oldPtr], [ret] =>
          ∃ₛ newSa : SigAction,
            ⌜ret = 0#64⌝ ∗
            (sigActionsOwn (updateSigActions acts (signum.truncate 32) newSa) ∗
              sigMaskOwn 0#64 ∗
              MuslSigactionGlobals pl ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsTo actPtr .full actBs ∗
              ptsTo oldPtr .full (leBytes64 (acts (signum.truncate 32)).handler ++
                leBytes64 (acts (signum.truncate 32)).mask) ∗
              ptsTo (oldPtr + 0x88#64) .full (leBytes32 ((acts (signum.truncate 32)).flags.truncate 32)))
      | _, _ => ⌜False⌝)

private def signalEnvCtx (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) : Arm64EnvCtx where
  symAddr s :=
    match s with
    | 0 => pl.symAddr "__sigaction"
    | 1 => pl.atomAddr sysv_signalAtom.id
    | _ => 0#64
  calls sym ccId spec :=
    sym = 0 ∧ ccId = 1 ∧
    ∃ actBs : List (BitVec 8), spec = sigactionSetOldUninitV5Spec pl dqThr thrByte acts actBs
  callsInd _ _ _ := False
  callConvs := sysvSignal_ccTable

private abbrev signalAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayoutMin 544 320 [.saved, .saved, .localAlloca 0 304]

private theorem signalAbPred_nonempty : ∃ ab, signalAbPred ab :=
  ⟨frameChunksAb 544#64 320 [.saved, .saved, .localAlloca 0 304], 544#64, by decide,
    fun _ => by decide, rfl⟩

private def signalProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := sysvSignal_l2, cc := 0, abPred := signalAbPred }

private theorem sigaction_v5_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8))
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    signalCodeCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv)
        (sigactionSetOldUninitV5Spec pl dqThr thrByte acts actBs)) := by
  have hCallee :=
    dunder_sigaction_set_old_uninit_sym_ok (onExit := onExit) (pl := pl)
      dqThr .full thrByte acts actBs
      hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
      hven_2c hven_138 hven_170 hven_1a0
  have hFn : sigactionCodeCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv)
        (sigactionSetOldUninitV5Spec pl dqThr thrByte acts actBs)) :=
    ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 224)
      (callConvToCallSig?_aapcs64C 3 1 224 .sysv (by omega) (by omega)) (Nat.le_refl 224)
      (fun rb => by
        have hargs : readCallConvArgs cc3_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
        rw [hargs]
        dsimp only [sigactionSetOldUninitV5Spec, mkV4GprSpec, matchGprList,
          sigactionSetOldUninitSpec, libcSigactionSetOldUninitSpec]
        exact Entails.refl _)
      (fun rb rb' => by
        have hargs : readCallConvArgs cc3_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
        have hrets : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
        rw [hargs, hrets]
        dsimp only [sigactionSetOldUninitV5Spec, mkV4GprSpec, matchGprList,
          sigactionSetOldUninitSpec, libcSigactionSetOldUninitSpec]
        exact Entails.refl _)
      hCallee
  exact Entails.trans (by dsimp only [signalCodeCtx]; exact sepConj_elim_right _ _) hFn

private theorem split_signal_alloca (a : BitVec 64) :
    ptsToUninit a 304 =
      (ptsToUninit a 16 ∗
       ptsToUninit (a + 16#64) 120 ∗
       ptsToUninit (a + 136#64) 4 ∗
       ptsToUninit (a + 140#64) 12 ∗
       ptsToUninit (a + 152#64) 8 ∗
       ptsToUninit (a + 160#64) 16 ∗
       ptsToUninit (a + 176#64) 16 ∗
       ptsToUninit (a + 192#64) 16 ∗
       ptsToUninit (a + 208#64) 16 ∗
       ptsToUninit (a + 224#64) 16 ∗
       ptsToUninit (a + 240#64) 16 ∗
       ptsToUninit (a + 256#64) 16 ∗
       ptsToUninit (a + 272#64) 16 ∗
       ptsToUninit (a + 288#64) 16) := by
  have h304 : (304 : Nat) =
      16 + (120 + (4 + (12 + (8 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))) := rfl
  rw [h304]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

private theorem merge_signal_act_alloca (a handler : BitVec 64) :
    (ptsTo (a + 152#64) .full (leBytes64 handler) ∗
     ptsTo (a + 160#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 176#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 192#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 208#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 224#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 240#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 256#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 272#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (a + 288#64) .full (leBytes32 0x10000000#32) ∗
     ptsTo (a + 292#64) .full (leBytes32 0#32 ++ leBytes64 0#64)) =
      ptsTo (a + 152#64) .full (signalActBytes handler) := by
  have h := merge_signal_act (a - 16#64) handler
  have hsub : ∀ k r : BitVec 64, (-16#64 : BitVec 64) + k = r → (a - 16#64) + k = a + r := by
    intro k r hkr
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, hkr]
  rw [hsub 168#64 152#64 rfl, hsub 176#64 160#64 rfl, hsub 192#64 176#64 rfl,
      hsub 208#64 192#64 rfl, hsub 224#64 208#64 rfl, hsub 240#64 224#64 rfl,
      hsub 256#64 240#64 rfl, hsub 272#64 256#64 rfl, hsub 288#64 272#64 rfl,
      hsub 304#64 288#64 rfl, hsub 308#64 292#64 rfl] at h
  exact h

private theorem reclaim_signal_alloca (a oldHandler oldMask : BitVec 64) (oldFlags : BitVec 32)
    (handler : BitVec 64) :
    (ptsTo a .full (leBytes64 oldHandler ++ leBytes64 oldMask) ∗
     ptsToUninit (a + 16#64) 120 ∗
     ptsTo (a + 0x88#64) .full (leBytes32 oldFlags) ∗
     ptsToUninit (a + 140#64) 12 ∗
     ptsTo (a + 152#64) .full (signalActBytes handler)) ⊢
    |==> ptsToUninit a 304 := by
  have h1 : ptsTo a .full (leBytes64 oldHandler ++ leBytes64 oldMask) ⊢ |==> ptsToUninit a 16 := by
    have hlen : (leBytes64 oldHandler ++ leBytes64 oldMask).length = 16 := rfl
    rw [← hlen]; exact ptsTo_uninit_of_full a _
  have h2 : ptsTo (a + 0x88#64) .full (leBytes32 oldFlags) ⊢ |==> ptsToUninit (a + 136#64) 4 := by
    have hlen : (leBytes32 oldFlags).length = 4 := rfl
    change ptsTo (a + 136#64) .full (leBytes32 oldFlags) ⊢ |==> ptsToUninit (a + 136#64) 4
    rw [← hlen]; exact ptsTo_uninit_of_full (a + 136#64) _
  have h3 : ptsTo (a + 152#64) .full (signalActBytes handler) ⊢ |==> ptsToUninit (a + 152#64) 152 := by
    simpa only [length_signalActBytes] using ptsTo_uninit_of_full (a + 152#64) (signalActBytes handler)
  have hJoin :
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 120 ∗ ptsToUninit (a + 136#64) 4 ∗
       ptsToUninit (a + 140#64) 12 ∗ ptsToUninit (a + 152#64) 152) = ptsToUninit a 304 := by
    have h304 : (304 : Nat) = 16 + (120 + (4 + (12 + 152))) := rfl
    symm; rw [h304]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  refine Entails.trans ?_ (bupd_mono (Entails.of_eq hJoin))
  refine Entails.trans (sepConj_mono h1 (sepConj_mono (bupd_intro _) (sepConj_mono h2
    (sepConj_mono (bupd_intro _) h3)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private theorem wpMidOps_stp_zero16_uninit_acc
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {off : Int} {addr : BitVec 64} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Acc Rest : SepProp}
    (hAddr : ab 0 + BitVec.ofInt 64 off = addr)
    (hCont :
      ((Acc ∗ ptsTo addr .full (leBytes64 0#64 ++ leBytes64 0#64)) ∗ Rest) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
          (.int .w64 (addr + 8#64) ::
           .int .w64 8#64 ::
           .int .w64 0#64 ::
           .int .w64 0#64 ::
           .int .w64 addr :: env) k) :
    (Acc ∗ (ptsToUninit addr 16 ∗ Rest)) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure (.allocaAddr 0 off) [] ::
         .pure (.const .w64 0#64) [] ::
         .pure (.const .w64 0#64) [] ::
         .store .w64 2 1 ::
         .pure (.const .w64 8#64) [] ::
         .pure (.bin .add .w64) [3, 0] ::
         .store .w64 0 2 :: rest) env k := by
  subst hAddr
  have hSplit16 : ptsToUninit (ab 0 + BitVec.ofInt 64 off) 16 =
      (ptsToUninit (ab 0 + BitVec.ofInt 64 off) 8 ∗
       ptsToUninit ((ab 0 + BitVec.ofInt 64 off) + 8#64) 8) :=
    ptsToUninit_split (ab 0 + BitVec.ofInt 64 off) 8 8 (by decide)
  rw [hSplit16]
  refine Entails.trans (by sep_perm :
    (Acc ∗ ((ptsToUninit (ab 0 + BitVec.ofInt 64 off) 8 ∗
      ptsToUninit ((ab 0 + BitVec.ofInt 64 off) + 8#64) 8) ∗ Rest)) ⊢
      (ptsToUninit (ab 0 + BitVec.ofInt 64 off) 8 ∗
        (ptsToUninit ((ab 0 + BitVec.ofInt 64 off) + 8#64) 8 ∗ (Acc ∗ Rest)))) ?_
  prog_pure_n 10
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) (w := .w64)
    (a := ab 0 + BitVec.ofInt 64 off) (v := .int .w64 0#64) rfl rfl rfl ?_
  change (ptsTo (ab 0 + BitVec.ofInt 64 off) .full (leBytes64 0#64) ∗ _) ⊢ _
  prog_pure_n 10
  refine Entails.trans (by sep_perm :
    (ptsTo (ab 0 + BitVec.ofInt 64 off) .full (leBytes64 0#64) ∗
      ptsToUninit ((ab 0 + BitVec.ofInt 64 off) + 8#64) 8 ∗ Acc ∗ Rest) ⊢
      (ptsToUninit ((ab 0 + BitVec.ofInt 64 off) + 8#64) 8 ∗
        (ptsTo (ab 0 + BitVec.ofInt 64 off) .full (leBytes64 0#64) ∗ Acc ∗ Rest))) ?_
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) (w := .w64)
    (a := (ab 0 + BitVec.ofInt 64 off) + 8#64) (v := .int .w64 0#64) rfl rfl rfl ?_
  change (ptsTo ((ab 0 + BitVec.ofInt 64 off) + 8#64) .full (leBytes64 0#64) ∗ _) ⊢ _
  refine Entails.trans ?_ hCont
  have hMerge :
      (ptsTo (ab 0 + BitVec.ofInt 64 off) .full (leBytes64 0#64) ∗
       ptsTo ((ab 0 + BitVec.ofInt 64 off) + 8#64) .full (leBytes64 0#64)) =
      ptsTo (ab 0 + BitVec.ofInt 64 off) .full (leBytes64 0#64 ++ leBytes64 0#64) := by
    rw [ptsTo_append (by decide)]
    rfl
  rw [← hMerge]
  sep_perm

private theorem signal_alloca_bounds {a : BitVec 64}
    (ha_ne : a ≠ 0#64) (ha_nw : a.toNat + 304 ≤ 2 ^ 64) :
    a + 152#64 ≠ 0#64 ∧
    (a + 152#64).toNat + 152 ≤ 2 ^ 64 ∧
    a ≠ 0#64 ∧
    a.toNat + 152 ≤ 2 ^ 64 := by
  have h152 : (a + 152#64).toNat = a.toNat + 152 := by
    rw [BitVec.toNat_add]
    change (a.toNat + 152) % 2 ^ 64 = a.toNat + 152
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, by omega, ha_ne, by omega⟩
  intro h0
  have : (a + 152#64).toNat = 0 := by rw [h0]; rfl
  omega

private def signalV5Spec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 1
    (fun xs => match xs with
      | [signum, handler] =>
          ⌜ValidMuslSignum (signum.truncate 32) ∧
            (handler = SIG_DFL ∨ handler = SIG_IGN ∨
             signum.truncate 32 = LINUX_SIGSEGV ∨ signum.truncate 32 = LINUX_SIGBUS)⌝ ∗
          sigActionsOwn acts ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [signum, _], [rv] =>
          ⌜rv = (acts (signum.truncate 32)).handler⌝ ∗
          (∃ₛ newSa : SigAction,
            sigActionsOwn (updateSigActions acts (signum.truncate 32) newSa)) ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _, _ => ⌜False⌝)

/-- Complete V5 `MidProg` WP proof of `sysvSignal_l2`. -/
private theorem sysv_signal_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (args : List Val) :
    (signalV5Spec pl dqThr thrByte acts).pre args ⊢
      wpProgCall arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
        { tlsBase := 0#64 } (fun out _ => onExit out) 1 0 args
        ((signalV5Spec pl dqThr thrByte acts).post args) := by
  dsimp only [signalV5Spec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
        { tlsBase := 0#64 } (fun out _ => onExit out) 1 0 a
        ((signalV5Spec pl dqThr thrByte acts).post a)) fun signum handler => ?_
  refine pure_sepConj_elim_left fun ⟨hvalid_sig, hdisp⟩ => ?_
  prog_inline
  intro ab hAb
  have hAb0Ne : ab 0 ≠ 0#64 := by
    rcases hAb with ⟨sp0, _, hMin, rfl⟩
    have hMin' : 544 ≤ sp0.toNat := hMin (by decide)
    intro h0
    have h1 : frameChunksAb sp0 320 [.saved, .saved, .localAlloca 0 304] 0 =
        sp0 + BitVec.ofInt 64 (-304) := rfl
    rw [h1] at h0
    have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at ht
    have hsp := sp0.isLt
    change (sp0.toNat + 18446744073709551312) % 2 ^ 64 = 0 at ht
    omega
  have hAllocaMid : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep sysvSignal_l2.allocas ab =
      allocaRes sysvSignal_l2.allocas ab := midAllocaRes_arm64_eq _ _
  rw [hAllocaMid]
  have hAllocaEq : sysvSignal_l2.allocas = [{ size := 304, align := 16 }] := by
    rw [sysvSignal_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  rw [hAllocaEq]
  dsimp only [allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
    ((sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]) ∗
      (⌜(ab 0).toNat + 304 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 304 ∗ emp)) ⊢
    (⌜(ab 0).toNat + 304 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 304 ∗ sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]))) ?_
  refine pure_sepConj_elim_left fun hAb0Nw => ?_
  have hvalid_act : ValidMuslSigactionSet (signum.truncate 32) (signalActBytes handler) :=
    ValidMuslSigactionSet.of_signal hvalid_sig hdisp
  obtain ⟨hact_ne, hact_nw, hold_ne, hold_nw⟩ := signal_alloca_bounds hAb0Ne hAb0Nw
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (split_signal_alloca (ab 0)))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢
      (emp ∗
        (ptsToUninit (ab 0 + 288#64) 16 ∗
         ptsToUninit (ab 0 + 152#64) 8 ∗
         ptsToUninit (ab 0 + 160#64) 16 ∗
         ptsToUninit (ab 0 + 176#64) 16 ∗
         ptsToUninit (ab 0 + 192#64) 16 ∗
         ptsToUninit (ab 0 + 208#64) 16 ∗
         ptsToUninit (ab 0 + 224#64) 16 ∗
         ptsToUninit (ab 0 + 240#64) 16 ∗
         ptsToUninit (ab 0 + 256#64) 16 ∗
         ptsToUninit (ab 0 + 272#64) 16 ∗
         ptsToUninit (ab 0) 16 ∗
         ptsToUninit (ab 0 + 16#64) 120 ∗
         ptsToUninit (ab 0 + 136#64) 4 ∗
         ptsToUninit (ab 0 + 140#64) 12 ∗
         sigActionsOwn acts ∗
         sigMaskOwn 0#64 ∗
         MuslSigactionGlobals pl ∗
         ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]))) ?_
  prog_enter
  -- Ops 0..4: `mov x4, x1; mov w3, #0x10000000; mov x29, sp`
  prog_pure_n 20
  -- Ops 5..11: `stp xzr, xzr, [sp, #0x130]` (`ab 0 + 288`)
  have hSplit288u : ptsToUninit (ab 0 + 288#64) 16 =
      (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 288#64 + 8#64) 8) :=
    ptsToUninit_split (ab 0 + 288#64) 8 8 (by decide)
  rw [hSplit288u]
  refine Entails.trans (by sep_perm :
    (emp ∗ ((ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 288#64 + 8#64) 8) ∗ _)) ⊢
      (ptsToUninit (ab 0 + 288#64) 8 ∗ (ptsToUninit (ab 0 + 288#64 + 8#64) 8 ∗ _))) ?_
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
      { tlsBase := 0#64 } (fun out _ => onExit out))
    (w := .w64) (a := ab 0 + 288#64) (v := .int .w64 0#64) rfl rfl rfl ?_
  change (ptsTo (ab 0 + 288#64) .full (leBytes64 0#64) ∗ _) ⊢ _
  prog_pure_n 10
  refine Entails.trans (by sep_perm :
    (ptsTo (ab 0 + 288#64) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 288#64 + 8#64) 8 ∗ _) ⊢
      (ptsToUninit (ab 0 + 288#64 + 8#64) 8 ∗ (ptsTo (ab 0 + 288#64) .full (leBytes64 0#64) ∗ _))) ?_
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
      { tlsBase := 0#64 } (fun out _ => onExit out))
    (w := .w64) (a := ab 0 + 288#64 + 8#64) (v := .int .w64 0#64) rfl
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
      BitVec.add_assoc]; rfl) rfl ?_
  change (ptsTo (ab 0 + 288#64 + 8#64) .full (leBytes64 0#64) ∗ _) ⊢ _
  have hMerge288 :
      (ptsTo (ab 0 + 288#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 288#64 + 8#64) .full (leBytes64 0#64)) =
      ptsTo (ab 0 + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64) := by
    rw [ptsTo_append (by decide)]; rfl
  refine Entails.trans (by rw [← hMerge288]; sep_perm :
    _ ⊢
      ptsToUninit (ab 0 + 152#64) 8 ∗
      ((emp ∗ ptsTo (ab 0 + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) ∗
        (ptsToUninit (ab 0 + 160#64) 16 ∗
         ptsToUninit (ab 0 + 176#64) 16 ∗
         ptsToUninit (ab 0 + 192#64) 16 ∗
         ptsToUninit (ab 0 + 208#64) 16 ∗
         ptsToUninit (ab 0 + 224#64) 16 ∗
         ptsToUninit (ab 0 + 240#64) 16 ∗
         ptsToUninit (ab 0 + 256#64) 16 ∗
         ptsToUninit (ab 0 + 272#64) 16 ∗
         ptsToUninit (ab 0) 16 ∗
         ptsToUninit (ab 0 + 16#64) 120 ∗
         ptsToUninit (ab 0 + 136#64) 4 ∗
         ptsToUninit (ab 0 + 140#64) 12 ∗
         sigActionsOwn acts ∗
         sigMaskOwn 0#64 ∗
         MuslSigactionGlobals pl ∗
         ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]))) ?_
  -- Ops 12..15: `add x2, sp, #0x10; add x1, sp, #0xa8; str x4, [sp, #0xa8]`
  prog_pure_n 10
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
      { tlsBase := 0#64 } (fun out _ => onExit out))
    (w := .w64) (a := ab 0 + 152#64) (v := .int .w64 handler) rfl rfl rfl ?_
  change (ptsTo (ab 0 + 152#64) .full (leBytes64 handler) ∗ _) ⊢ _
  refine Entails.trans (by
    rw [← sepConj_assoc, sepConj_comm (ptsTo (ab 0 + 152#64) .full (leBytes64 handler))]
    exact Entails.rfl) ?_
  -- Ops 16..71: 8× `stp xzr, xzr` at `ab 0 + {160, 176, 192, 208, 224, 240, 256, 272}`
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  refine wpMidOps_stp_zero16_uninit_acc rfl ?_
  -- Split `ab 0 + 288` (16B zeros) into 4B + 12B for `str w3, [sp, #0x130]`
  have hSplit288 :
      ptsTo (ab 0 + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
        (ptsTo (ab 0 + 288#64) .full (leBytes32 0#32) ∗
         ptsTo (ab 0 + 292#64) .full (leBytes32 0#32 ++ leBytes64 0#64)) := by
    have hbytes : (leBytes64 0#64 ++ leBytes64 0#64) =
        leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes64 0#64) := rfl
    rw [hbytes, ptsTo_append (by decide), BitVec.add_assoc]
    rfl
  -- Ops 72..74: `str w3, [sp, #0x130]`
  prog_pure_n 10
  refine Entails.trans (by
    rw [hSplit288]; sep_perm : _ ⊢
      ptsTo (ab 0 + 288#64) .full (leBytes32 0#32) ∗
      (ptsTo (ab 0 + 292#64) .full (leBytes32 0#32 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 152#64) .full (leBytes64 handler) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 176#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 192#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 208#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 224#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 240#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 256#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsTo (ab 0 + 272#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
       ptsToUninit (ab 0) 16 ∗
       ptsToUninit (ab 0 + 16#64) 120 ∗
       ptsToUninit (ab 0 + 136#64) 4 ∗
       ptsToUninit (ab 0 + 140#64) 12 ∗
       sigActionsOwn acts ∗
       sigMaskOwn 0#64 ∗
       MuslSigactionGlobals pl ∗
       ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) ?_
  refine wpOps_store_full_pulled_erased
    (A := progArch arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
      { tlsBase := 0#64 } (fun out _ => onExit out))
    (w := .w32) (a := ab 0 + 288#64) (oldBs := leBytes32 0#32) (v := .int .w32 0x10000000#32)
    rfl rfl rfl (by decide) ?_
  change (ptsTo (ab 0 + 288#64) .full (leBytes32 0x10000000#32) ∗ _) ⊢ _
  -- Op 75: `bl __sigaction(signum, ab 0 + 152, ab 0)`
  refine wpProgOps_call_ext_gpr1 (P := signalProg) (ext := signalEnvCtx pl dqThr thrByte acts)
    (onExit := onExit) (sym := 0) (cc := 1) (nArgs := 3)
    (preFn := fun xs => match xs with
      | [s, actPtr, oldPtr] =>
          ⌜actPtr ≠ 0#64 ∧ actPtr.toNat + 152 ≤ 2 ^ 64 ∧
            oldPtr ≠ 0#64 ∧ oldPtr.toNat + 152 ≤ 2 ^ 64 ∧
            ValidMuslSigactionSet (s.truncate 32) (signalActBytes handler)⌝ ∗
          sigActionsOwn acts ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo actPtr .full (signalActBytes handler) ∗
          ptsToUninit oldPtr 16 ∗
          ptsToUninit (oldPtr + 0x88#64) 4
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [s, actPtr, oldPtr], [ret] =>
          ∃ₛ newSa : SigAction,
            ⌜ret = 0#64⌝ ∗
            (sigActionsOwn (updateSigActions acts (s.truncate 32) newSa) ∗
              sigMaskOwn 0#64 ∗
              MuslSigactionGlobals pl ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsTo actPtr .full (signalActBytes handler) ∗
              ptsTo oldPtr .full (leBytes64 (acts (s.truncate 32)).handler ++
                leBytes64 (acts (s.truncate 32)).mask) ∗
              ptsTo (oldPtr + 0x88#64) .full (leBytes32 ((acts (s.truncate 32)).flags.truncate 32)))
      | _, _ => ⌜False⌝)
    (xs := [signum, ab 0 + 152#64, ab 0])
    (F := ptsToUninit (ab 0 + 16#64) 120 ∗ ptsToUninit (ab 0 + 140#64) 12)
    rfl ⟨rfl, rfl, signalActBytes handler, rfl⟩ rfl rfl ?_ fun rv => ?_
  · dsimp only
    have hPure :
        ab 0 + 152#64 ≠ 0#64 ∧ (ab 0 + 152#64).toNat + 152 ≤ 2 ^ 64 ∧
        ab 0 ≠ 0#64 ∧ (ab 0).toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (signum.truncate 32) (signalActBytes handler) :=
      ⟨hact_ne, hact_nw, hold_ne, hold_nw, hvalid_act⟩
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hPure Entails.rfl))
    rw [← merge_signal_act_alloca (ab 0) handler]
    sep_perm
  · dsimp only
    refine Entails.trans (by
      simp only [sepExists_sepConj_left]; exact Entails.refl _) ?_
    refine sepExists_elim fun newSa => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun hrv0 => ?_)
    subst hrv0
    -- Ops 76..82: `ldr x1, [sp, #0x10]; cmp w0, #0; csinv x0, x1, xzr, ge; ret`
    prog_pure_n 10
    refine Entails.trans (by sep_perm :
      _ ⊢
        ptsTo (ab 0) .full (leBytes64 (acts (signum.truncate 32)).handler ++
          leBytes64 (acts (signum.truncate 32)).mask) ∗
        (sigActionsOwn (updateSigActions acts (signum.truncate 32) newSa) ∗
         sigMaskOwn 0#64 ∗
         MuslSigactionGlobals pl ∗
         ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
         ptsTo (ab 0 + 152#64) .full (signalActBytes handler) ∗
         ptsTo (ab 0 + 0x88#64) .full (leBytes32 ((acts (signum.truncate 32)).flags.truncate 32)) ∗
         ptsToUninit (ab 0 + 16#64) 120 ∗
         ptsToUninit (ab 0 + 140#64) 12)) ?_
    have hReadOldH :
        ((leBytes64 (acts (signum.truncate 32)).handler ++ leBytes64 (acts (signum.truncate 32)).mask).drop 0).take 8 =
          leBytes64 (acts (signum.truncate 32)).handler := by
      rw [List.drop_zero]
      exact List.take_left' (AtomSep.Pure.leBytes64_length _)
    refine wpOps_load_slice_erased
      (A := progArch arm64V4Arch .erased signalProg (signalEnvCtx pl dqThr thrByte acts)
        { tlsBase := 0#64 } (fun out _ => onExit out))
      (w := .w64) (off := 0)
      (by simp [envGet])
      (by simp only [MemW.bytes, List.length_append, AtomSep.Pure.leBytes64_length]; omega) ?_
    rw [show MemW.w64.bytes = 8 from rfl, hReadOldH, val_decodeLE_leBytes64]
    prog_steps
    -- Reclaim `ptsToUninit (ab 0) 304` and pack postcondition
    have hReclaim := reclaim_signal_alloca (ab 0)
      (acts (signum.truncate 32)).handler (acts (signum.truncate 32)).mask
      ((acts (signum.truncate 32)).flags.truncate 32) handler
    have hPackSa :
        sigActionsOwn (updateSigActions acts (signum.truncate 32) newSa) ⊢
          (∃ₛ sa : SigAction, sigActionsOwn (updateSigActions acts (signum.truncate 32) sa)) :=
      sepExists_intro (fun sa => sigActionsOwn (updateSigActions acts (signum.truncate 32) sa)) newSa
    refine Entails.trans (Q :=
      (ptsTo (ab 0) .full (leBytes64 (acts (signum.truncate 32)).handler ++
         leBytes64 (acts (signum.truncate 32)).mask) ∗
       ptsToUninit (ab 0 + 16#64) 120 ∗
       ptsTo (ab 0 + 0x88#64) .full (leBytes32 ((acts (signum.truncate 32)).flags.truncate 32)) ∗
       ptsToUninit (ab 0 + 140#64) 12 ∗
       ptsTo (ab 0 + 152#64) .full (signalActBytes handler)) ∗
      (sigActionsOwn (updateSigActions acts (signum.truncate 32) newSa) ∗
       sigMaskOwn 0#64 ∗
       MuslSigactionGlobals pl ∗
       ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hReclaim Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    dsimp only [signalV5Spec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hPackSa Entails.rfl)) ?_
    refine sepConj_mono (pure_sepConj_intro_left hAb0Nw (by sep_perm))
      (pure_sepConj_intro_left rfl Entails.rfl)

/-- `sysv_signalAtom` satisfies `signalSpec pl dqThr thrByte acts`. -/
theorem signal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sysv_signalAtom.id)
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  have hVenLive : signalCodeCtx pl ⊢ AtomLiveVeneersLoaded sysv_signalAtom sysvSignal_hints pl :=
    Entails.trans (affine_elim (signalCodeCtx pl)) <|
      atomLiveVeneersLoaded_of_relocs fun r hr _ _ => by
        simp only [sysv_signalAtom, List.mem_singleton] at hr
        subst hr
        exact hven_44
  have hExt : Arm64ExtSound onExit (signalCodeCtx pl) (signalEnvCtx pl dqThr thrByte acts)
      (fun s => if s = 0 then 224 else 544) .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, actBs, rfl⟩
    change some cc3_1 = some c at hLk; cases hLk
    change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 224 .sysv = some sig' at hSig
    rw [callConvToCallSig?_aapcs64C 3 1 224 .sysv (by omega) (by omega)] at hSig; cases hSig
    exact sigaction_v5_fnSpecAt dqThr thrByte acts actBs
      hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
      hven_2c hven_138 hven_170 hven_1a0
  have hLinked : Arm64ProgLinked onExit (signalCodeCtx pl) signalProg
      (signalEnvCtx pl dqThr thrByte acts) (fun s => if s = 0 then 224 else 544) .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := 1)
      (mf := { fn := sysvSignal_l2, cc := 0, abPred := signalAbPred }) (cc := sysvSignal_cc) rfl
      fun envCtx _ _ _ hEnvCalls =>
        (Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines (fnHi := sysvSignal_l2) (fnLo := sysvSignal_l1)
          (hPers := (inferInstance : SepPersistent (signalCodeCtx pl)))
          rfl (Entails.refl _)
          (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased (signalCodeCtx pl)
            (inferInstance : SepPersistent (signalCodeCtx pl)) sysvSignal_l1
            ProofLib.V4.L2.L2Hints.default
            (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch (signalCodeCtx pl))
            (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
          (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit sysv_signalAtom pl
            (signalCodeCtx pl) sysvSignal_ccTable sysvSignal_cc sysvSignal_hints sysvSignal_l1
            envCtx 224 (fun _ => 224)
            rfl (fun _ h => h) (by decide)
            (by dsimp only [signalCodeCtx]; exact sepConj_elim_left _ _)
            hVenLive sysvSignal_atom_ok (fun _ _ => Nat.le_refl _)
            (by
              intro desc calleeCc sig spec hMem hCc hSig hCall
              simp only [sysvSignal_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
              subst hMem
              change some cc3_1 = some calleeCc at hCc; cases hCc
              rw [callConvToCallSig?_aapcs64C 3 1 224 .sysv (by omega) (by omega)] at hSig; cases hSig
              refine ⟨rfl, ?_⟩
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero, signalEnvCtx] using hEnvCalls 0 1 cc3_1 (CallSig.c 3 1 224 .sysv) spec
                rfl (callConvToCallSig?_aapcs64C 3 1 224 .sysv (by omega) (by omega)) hCall))).to_with
          signalAbPred_nonempty
  have hOk : AbiCallOk onExit (pl.atomAddr sysv_signalAtom.id) (signalCodeCtx pl)
      (V4CallSpec.toAbiSpec sysvSignal_cc 544 (signalV5Spec pl dqThr thrByte acts)) .sysv :=
    abiCallOk_of_wpProgCall_noTpidr (sym := 1) (ccId := 0) (cc := sysvSignal_cc)
      (sig := CallSig.c 2 1 544 .sysv) (spec := signalV5Spec pl dqThr thrByte acts)
      hLinked rfl (callConvToCallSig?_aapcs64C 2 1 544 .sysv (by omega) (by omega))
      (sysv_signal_wp dqThr thrByte acts)
  refine AbiCallOk.conseq (Nat.le_refl 544) ?_ ?_ hOk
  · intro rb
    have hargs : readCallConvArgs sysvSignal_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    dsimp only [signalSpec, V4CallSpec.toAbiSpec]; rw [hargs]
    dsimp only [signalV5Spec, mkV4GprSpec, matchGprList]
    exact Entails.refl _
  · intro rb rb'
    have hargs : readCallConvArgs sysvSignal_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    have hrets : readCallConvRets sysvSignal_cc rb' = [.int .w64 rb'.x0] := rfl
    dsimp only [signalSpec, V4CallSpec.toAbiSpec]; rw [hargs, hrets]
    dsimp only [signalV5Spec, mkV4GprSpec, matchGprList]
    exact Entails.refl _

@[fn_spec "signal"]
theorem signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sysv_signal"]
theorem sysv_signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__sysv_signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sysv_signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "bsd_signal"]
theorem bsd_signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "bsd_signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "bsd_signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

end VerifiedLibraries.MuslRust

end
