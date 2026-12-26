/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.Coins

/-!
# Shared `Reaches` & `ptsTo` Combinators (`Cli.SpqrSendArmsSimple`)

Shared `Reaches`/uninit/byte-slice combinators used by `SpqrSendPrologueBase` and `SpqrSend1a` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CodeAtomLoaded ptsTo
  ptsToUninit Reaches sepConj_mono_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved)

theorem arm_ctx_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem arm_ctx_memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx CoinsCodeCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem arm_simd_eq {rb0 rb1 rb2 : MachineRegs} (h : SimdCalleeSaved rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb2 := by
  unfold SimdCalleeSaved at h ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h

attribute [local irreducible] CliSpqrSendLoadedCtx

theorem arm_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame := by sep_frame; exact Entails.rfl)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) : Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr len hk)

theorem arm_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post)
    (hperm : P ⊢ ptsTo p .full bs ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs))
      (bupd_frame_r _ R))) hk

theorem arm_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base p : BitVec 64) (m n : Nat)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega) (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsToUninit p n) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by subst hp; rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem arm_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (base p : BitVec 64) (m n : Nat) (hlen : bs.length = n)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega) (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  arm_forget (R := ptsToUninit base m ∗ R) p n hlen (arm_merge base p m n hk hp h (by sep_perm))
    (Entails.trans hperm (by sep_perm))

theorem ptsTo_split2 (p : BitVec 64) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) := by
  conv_lhs => rw [← List.take_append_drop n0 bs]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

theorem ptsTo_join2 (p : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (h0 : b0.length = n0) (h1 : b1.length = n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo (p + BitVec.ofNat 64 n0) .full b1) = ptsTo p .full (b0 ++ b1) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := b0) (bs2 := b1)
    (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

end LibsignalBinary.Proofs.Cli.SpqrSendArmsSimple
