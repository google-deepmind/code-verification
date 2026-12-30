/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Generated.MemmoveDecomp
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem

/-!
# `memmove` Generic ProofLib V5 Copy Loops & Disjoint Instantiations (`MemmoveBase`)

Shared buffer-slice invariants (`MemmoveDstPrefix`, `DstSuffix`, `FwdBufBs`, `BwdBufBs`),
width-generic ProofLib V5 (`MidProg` / `progArch`) buffer load/store steppers (`wpOps_load_buf_v5`,
`wpOps_store_buf_v5`), generic forward (blocks `3..16`) and backward (blocks `17..26`) copy-loop
proofs parameterized by `Inv : Nat → SepProp`, and their disjoint-buffer instantiations for
`memmove_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L1
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.MemmoveDecomp

/-! ## 1. Buffer-Slice Invariants & Pure Helpers -/

public section

/-- Destination buffer `[dst, dst + srcBs.length)` (`k ≤ srcBs.length`) whose first `k` bytes
    hold `srcBs.take k` and whose remaining `srcBs.length - k` bytes are `ptsToUninit`. -/
@[expose] def MemmoveDstPrefix (dst : BitVec 64) (srcBs : List (BitVec 8)) (k : Nat) : SepProp :=
  ptsTo dst .full (srcBs.take k) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (srcBs.length - k)

theorem memmoveDstPrefix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = MemmoveDstPrefix dst srcBs 0 := by
  unfold MemmoveDstPrefix
  simp only [List.take_zero, ptsTo_nil, BitVec.add_zero, Nat.sub_zero, emp_sepConj]

theorem memmoveDstPrefix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    MemmoveDstPrefix dst srcBs srcBs.length = ptsTo dst .full srcBs := by
  unfold MemmoveDstPrefix
  simp only [List.take_length, Nat.sub_self, ptsToUninit_zero, sepConj_emp]

/-- Destination buffer `[dst, dst + srcBs.length)` (`rem ≤ srcBs.length`) whose first `rem` bytes
    are `ptsToUninit` and whose trailing `srcBs.length - rem` bytes hold `srcBs.drop rem`. -/
@[expose] def DstSuffix (dst : BitVec 64) (srcBs : List (BitVec 8)) (rem : Nat) : SepProp :=
  ptsToUninit dst rem ∗
    ptsTo (dst + BitVec.ofNat 64 rem) .full (srcBs.drop rem)

theorem dstSuffix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = DstSuffix dst srcBs srcBs.length := by
  unfold DstSuffix
  simp only [List.drop_length, ptsTo_nil, sepConj_emp]

theorem dstSuffix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstSuffix dst srcBs 0 = ptsTo dst .full srcBs := by
  unfold DstSuffix
  simp only [ptsToUninit_zero, BitVec.add_zero, List.drop_zero, emp_sepConj]

/-- Current buffer contents after `k` forward-copied bytes (`dstOff ≤ srcOff`). -/
@[expose] def FwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff k : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k)

theorem fwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    FwdBufBs bufBs dstOff srcOff 0 = bufBs := by
  unfold FwdBufBs
  rw [readSlice_zero, writeSlice_nil]

/-- Current buffer contents with `rem` backward-copied bytes remaining (`srcOff ≤ dstOff`). -/
@[expose] def BwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff n rem : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs (dstOff + rem) (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem))

theorem bwdBufBs_full (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n n = bufBs := by
  unfold BwdBufBs
  rw [Nat.sub_self, readSlice_zero, writeSlice_nil]

theorem bwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n 0 =
      AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n) := by
  unfold BwdBufBs
  simp only [Nat.add_zero, Nat.sub_zero]

end -- public section

private theorem take_append_readSlice {bs : List (BitVec 8)} {off w : Nat} :
    bs.take off ++ AtomSep.Pure.readSlice bs off w = bs.take (off + w) :=
  (List.take_add (l := bs) (i := off) (j := w)).symm

private theorem bv64_or_zero_left (x : BitVec 64) : (0#64 ||| x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_add_ofNat (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) :=
  ProofLib.Core.V5.bv64_add_ofNat x a b

private theorem bv64_sub_one_ofNat {n : Nat} :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + BitVec.ofNat 64 1 by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
  rw [BitVec.add_sub_cancel]

private theorem bv64_sub_eight_ofNat {a b : Nat} :
    BitVec.ofNat 64 (a + (b + 1) * 8) - 8#64 = BitVec.ofNat 64 (a + b * 8) := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show a + (b + 1) * 8 = (a + b * 8) + 8 by omega,
      show BitVec.ofNat 64 ((a + b * 8) + 8) = BitVec.ofNat 64 (a + b * 8) + BitVec.ofNat 64 8 by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
  rw [BitVec.add_sub_cancel]

/-! ## 2. Width-Generic ProofLib V5 Buffer & Uninit Store Steppers -/

section WpMemHelpers

variable {P : MidProg} {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

public section

/-- Width-generic ProofLib V5 load from `ptsTo base dq bs` at byte offset `off`. -/
theorem wpOps_load_buf_v5 {w : MemW} {addrVar : VarId}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (Val.decodeLE w (AtomSep.Pure.readSlice bs off w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load w addrVar :: rest) env k :=
  wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P envCtx cfg onExit)
    hAddr hBnd hCont

/-- Width-generic ProofLib V5 store into `ptsTo base .full fullBs` at byte offset `off`. -/
theorem wpOps_store_buf_v5 {w : MemW} {addrVar valVar : VarId}
    {base : BitVec 64} {fullBs outBs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hOut : AtomSep.Pure.writeSlice fullBs off (Val.encodeLE w (envGet env valVar)) = outBs)
    (hCont : (ptsTo base .full outBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest env k) :
    (ptsTo base .full fullBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store w addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := progArch arm64V4Arch .erased P envCtx cfg onExit)
    (newBs := Val.encodeLE w (envGet env valVar)) (off := off) (endOff := off + w.bytes)
    hAddr rfl (Val.encodeLE_length w _) hBnd rfl ?_
  have hEq : fullBs.take off ++ Val.encodeLE w (envGet env valVar) ++ fullBs.drop (off + w.bytes) =
      outBs := by
    rw [← hOut]; unfold AtomSep.Pure.writeSlice; rw [Val.encodeLE_length w _]
  rw [hEq]
  exact hCont

end -- public section

private theorem dstPrefix_step_split {dst : BitVec 64} {srcBs : List (BitVec 8)} {pos w : Nat}
    (hdst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hkw : pos + w ≤ srcBs.length) :
    MemmoveDstPrefix dst srcBs pos ⊢
      ptsToUninit (dst + BitVec.ofNat 64 pos) w ∗
        (ptsTo dst .full (srcBs.take pos) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w))) := by
  have hu_split :
      ptsToUninit (dst + BitVec.ofNat 64 pos) (srcBs.length - pos) =
        (ptsToUninit (dst + BitVec.ofNat 64 pos) w ∗
          ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w))) := by
    conv => lhs; rw [show srcBs.length - pos = w + (srcBs.length - (pos + w)) by omega]
    rw [ptsToUninit_add (by omega), bv64_add_ofNat]
  unfold MemmoveDstPrefix; rw [hu_split]; sep_perm

private theorem dstPrefix_step_merge {dst : BitVec 64} {srcBs newBs : List (BitVec 8)} {pos w : Nat}
    (hdst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hkw : pos + w ≤ srcBs.length)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs pos w) :
    (ptsTo (dst + BitVec.ofNat 64 pos) .full newBs ∗
      (ptsTo dst .full (srcBs.take pos) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w)))) ⊢
      MemmoveDstPrefix dst srcBs (pos + w) := by
  have hlen_tk : (srcBs.take pos).length = pos := by simp; omega
  have hpts_merge :
      (ptsTo dst .full (srcBs.take pos) ∗ ptsTo (dst + BitVec.ofNat 64 pos) .full newBs) =
        ptsTo dst .full (srcBs.take (pos + w)) := by
    rw [hnew]
    have happ := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := srcBs.take pos) (bs2 := AtomSep.Pure.readSlice srcBs pos w)
      (by rw [hlen_tk, AtomSep.Pure.readSlice_length hkw]; omega)
    rw [hlen_tk, take_append_readSlice] at happ
    exact happ.symm
  unfold MemmoveDstPrefix; rw [← hpts_merge]; sep_perm

private theorem wpOps_fwd_store_uninit {w : MemW} {addrVar valVar : VarId}
    {dst : BitVec 64} {srcBs : List (BitVec 8)} {pos : Nat} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 pos)
    (hVal : envGet env valVar = Val.decodeLE w (AtomSep.Pure.readSlice srcBs pos w.bytes))
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hBnd : pos + w.bytes ≤ srcBs.length)
    (hCont : (MemmoveDstPrefix dst srcBs (pos + w.bytes) ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest env k) :
    (MemmoveDstPrefix dst srcBs pos ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store w addrVar valVar :: rest) env k := by
  have hEnc : Val.encodeLE w (envGet env valVar) = AtomSep.Pure.readSlice srcBs pos w.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE w (AtomSep.Pure.readSlice_length hBnd)
  refine Entails.trans (sepConj_mono_left R (dstPrefix_step_split hDst hBnd)) ?_
  refine Entails.trans (Q := ptsToUninit (dst + BitVec.ofNat 64 pos) w.bytes ∗
    ((ptsTo dst .full (srcBs.take pos) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (pos + w.bytes)) (srcBs.length - (pos + w.bytes))) ∗ R))
    (by sep_perm) ?_
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased P envCtx cfg onExit) rfl hAddr rfl ?_
  change (ptsTo (dst + BitVec.ofNat 64 pos) .full (Val.encodeLE w (envGet env valVar)) ∗
    ((ptsTo dst .full (srcBs.take pos) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (pos + w.bytes)) (srcBs.length - (pos + w.bytes))) ∗ R)) ⊢ _
  refine Entails.trans (Q := ((ptsTo (dst + BitVec.ofNat 64 pos) .full (Val.encodeLE w (envGet env valVar)) ∗
    (ptsTo dst .full (srcBs.take pos) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (pos + w.bytes)) (srcBs.length - (pos + w.bytes)))) ∗ R))
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left R (dstPrefix_step_merge hDst hBnd hEnc)) hCont

private theorem dstSuffix_step_split {dst : BitVec 64} {srcBs : List (BitVec 8)}
    {remBefore remAfter w : Nat}
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w = remBefore) :
    DstSuffix dst srcBs remBefore ⊢
      ptsToUninit (dst + BitVec.ofNat 64 remAfter) w ∗
        (ptsToUninit dst remAfter ∗
          ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) := by
  have hu_split :
      ptsToUninit dst remBefore =
        (ptsToUninit dst remAfter ∗ ptsToUninit (dst + BitVec.ofNat 64 remAfter) w) := by
    rw [← hSub, ptsToUninit_add (by omega)]
  unfold DstSuffix; rw [hu_split]; sep_perm

private theorem dstSuffix_step_merge {dst : BitVec 64} {srcBs newBs : List (BitVec 8)}
    {remBefore remAfter w : Nat}
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w = remBefore)
    (hNew : newBs = AtomSep.Pure.readSlice srcBs remAfter w) :
    (ptsTo (dst + BitVec.ofNat 64 remAfter) .full newBs ∗
      (ptsToUninit dst remAfter ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore))) ⊢
      DstSuffix dst srcBs remAfter := by
  have hbnd : remAfter + w ≤ srcBs.length := by omega
  have hpts_merge :
      (ptsTo (dst + BitVec.ofNat 64 remAfter) .full newBs ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) =
      ptsTo (dst + BitVec.ofNat 64 remAfter) .full (srcBs.drop remAfter) := by
    rw [hNew]
    have hlen_w : (AtomSep.Pure.readSlice srcBs remAfter w).length = w :=
      AtomSep.Pure.readSlice_length hbnd
    have hlen_dr : (srcBs.drop remBefore).length = srcBs.length - remBefore := by simp
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 remAfter) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs remAfter w) (bs2 := srcBs.drop remBefore)
      (by rw [hlen_w, hlen_dr]; omega)
    have hslice_eq :
        AtomSep.Pure.readSlice srcBs remAfter w ++ srcBs.drop remBefore = srcBs.drop remAfter := by
      have h1 := readSlice_append_drop srcBs (rem := remBefore) (w := w) (by omega)
      rwa [show remBefore - w = remAfter by omega] at h1
    rw [hlen_w, bv64_add_ofNat, hSub, hslice_eq] at happ
    exact happ.symm
  unfold DstSuffix; rw [← hpts_merge]; sep_perm

private theorem wpOps_bwd_store_uninit {w : MemW} {addrVar valVar : VarId}
    {dst : BitVec 64} {srcBs : List (BitVec 8)} {remBefore remAfter : Nat} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 remAfter)
    (hVal : envGet env valVar = Val.decodeLE w (AtomSep.Pure.readSlice srcBs remAfter w.bytes))
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w.bytes = remBefore)
    (hCont : (DstSuffix dst srcBs remAfter ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest env k) :
    (DstSuffix dst srcBs remBefore ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store w addrVar valVar :: rest) env k := by
  have hbnd : remAfter + w.bytes ≤ srcBs.length := by omega
  have hEnc : Val.encodeLE w (envGet env valVar) = AtomSep.Pure.readSlice srcBs remAfter w.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE w (AtomSep.Pure.readSlice_length hbnd)
  refine Entails.trans (sepConj_mono_left R (dstSuffix_step_split hDst hRem hSub)) ?_
  refine Entails.trans (Q := ptsToUninit (dst + BitVec.ofNat 64 remAfter) w.bytes ∗
    ((ptsToUninit dst remAfter ∗
      ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) ∗ R))
    (by sep_perm) ?_
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArch arm64V4Arch .erased P envCtx cfg onExit) rfl hAddr rfl ?_
  change (ptsTo (dst + BitVec.ofNat 64 remAfter) .full (Val.encodeLE w (envGet env valVar)) ∗
    ((ptsToUninit dst remAfter ∗
      ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) ∗ R)) ⊢ _
  refine Entails.trans (Q := ((ptsTo (dst + BitVec.ofNat 64 remAfter) .full (Val.encodeLE w (envGet env valVar)) ∗
    (ptsToUninit dst remAfter ∗
      ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore))) ∗ R))
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left R (dstSuffix_step_merge hDst hRem hSub hEnc)) hCont

end WpMemHelpers

/-! ## 3. Generic Forward (Blocks 3–16) & Backward (Blocks 17–26) V5 WP Loops -/

section GenericLoops

variable {P : MidProg} {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64}
  {post tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

public section

/-- Block 27 (`+0x120`): `mov x0, x7; ret`. -/
theorem memmove_wp_ret {Pre : SepProp} {dst : BitVec 64}
    (hPost : Pre ⊢ post [.int .w64 dst]) :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
      memmove_l2 ab post tailPost onExit 27 [.int .w64 dst] := by
  prog_steps_block
  simpa [bv64_or_zero_left] using hPost

/-- One atomic `w`-width load/store step over `Inv : Nat → SepProp` at byte offset `off`,
    transitioning `Inv sBefore` to `Inv sAfter`. -/
abbrev StepCopy (w : MemW) (P : MidProg) (envCtx : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (dst src : BitVec 64) (Inv : Nat → SepProp) (off sBefore sAfter : Nat) : Prop :=
  ∃ v : Val,
    (∀ {env rest cont sVar}, (envGet env sVar).as64 = src + BitVec.ofNat 64 off →
      (Inv sBefore ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit rest (v :: env) cont) →
      Inv sBefore ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit (.load w sVar :: rest) env cont) ∧
    (∀ {env rest cont dVar vVar}, (envGet env dVar).as64 = dst + BitVec.ofNat 64 off →
      envGet env vVar = v →
      (Inv sAfter ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit rest env cont) →
      Inv sBefore ⊢ wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        ab onExit (.store w dVar vVar :: rest) env cont)

end -- public section

private theorem memmove_wp_fwd_tail_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (tailLeft kBase idx : Nat)
    (hn_lt : n < 2 ^ 64) (hsum : kBase + idx + tailLeft = n)
    (hStep1 : ∀ k, k + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv k k (k + 1))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv (kBase + idx) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 15
        [.int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (dst + BitVec.ofNat 64 kBase),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 (idx + tailLeft)),
         .int .w64 (src + BitVec.ofNat 64 kBase)] := by
  induction tailLeft generalizing idx with
  | zero =>
      prog_steps_block
      prog_branch_true by simp
      rw [show kBase + idx = n by omega]
      exact memmove_wp_ret hRet
  | succ t ih =>
      prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hcmp
        have heq : BitVec.ofNat 64 (idx + (t + 1)) = BitVec.ofNat 64 idx := LawfulBEq.eq_of_beq hcmp
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      prog_steps_block
      obtain ⟨_, hLd, hSt⟩ := hStep1 (kBase + idx) (by omega)
      refine hLd (by exact bv64_add_ofNat src kBase idx) ?_
      prog_steps_block
      refine hSt (by exact bv64_add_ofNat dst kBase idx) rfl ?_
      prog_steps_block
      have hx1' : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hx1', show kBase + idx + 1 = kBase + (idx + 1) by omega,
          show idx + (t + 1) = idx + 1 + t by omega]
      exact ih (idx + 1) (by omega)

private theorem memmove_wp_fwd_tail_enter_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (kBase rem : Nat)
    (hn_lt : n < 2 ^ 64) (hsum : kBase + rem = n)
    (hStep1 : ∀ k, k + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv k k (k + 1))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv kBase ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 14
        [.int .w64 (dst + BitVec.ofNat 64 kBase),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (src + BitVec.ofNat 64 kBase)] := by
  prog_steps_block
  simpa only [Nat.add_zero, Nat.zero_add] using
    memmove_wp_fwd_tail_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (tailPost := tailPost) (onExit := onExit)
      Inv rem kBase 0 hn_lt (by omega) hStep1 hRet

private theorem memmove_wp_fwd_words_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (wordsLeft k wIdx rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_eq : k + rem = n) (hw_sum : wIdx + wordsLeft = rem / 8)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 P envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv (k + wIdx * 8) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 11
        [.int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (dst + BitVec.ofNat 64 k),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 (rem / 8)),
         .int .w64 (src + BitVec.ofNat 64 k),
         .int .w64 (BitVec.ofNat 64 (wIdx * 8)),
         .int .w64 (BitVec.ofNat 64 ((rem / 8) * 8))] := by
  induction wordsLeft generalizing wIdx with
  | zero =>
      have hw_eq : wIdx = rem / 8 := by omega
      subst hw_eq
      prog_steps_block
      prog_branch_false by simp
      prog_steps_block
      rw [sub_lsl3_div8_eq (rem := rem) (by omega),
          bv64_add_ofNat dst k (rem / 8 * 8), bv64_add_ofNat src k (rem / 8 * 8)]
      exact memmove_wp_fwd_tail_enter_generic Inv (k + rem / 8 * 8) (rem % 8) hn_lt (by omega) hStep1 hRet
  | succ w ih =>
      prog_steps_block
      prog_branch_true by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      prog_steps_block
      obtain ⟨_, hLd, hSt⟩ := hStep8 (k + wIdx * 8) (by omega)
      refine hLd (by exact bv64_add_ofNat src k (wIdx * 8)) ?_
      prog_steps_block
      refine hSt (by exact bv64_add_ofNat dst k (wIdx * 8)) rfl ?_
      prog_steps_block
      have hx5' : BitVec.ofNat 64 (wIdx * 8) + 8#64 = BitVec.ofNat 64 ((wIdx + 1) * 8) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul]
      rw [hx5', show k + wIdx * 8 + 8 = k + (wIdx + 1) * 8 by omega]
      exact ih (wIdx + 1) (by omega)

private theorem memmove_wp_fwd_head_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem k : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_eq : k + rem = n)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 P envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv k ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 5
        [.int .w64 (dst + BitVec.ofNat 64 k),
         .int .w64 (src + BitVec.ofNat 64 n),
         .int .w64 dst,
         .int .w64 (src + BitVec.ofNat 64 n),
         .int .w64 (src + BitVec.ofNat 64 k)] := by
  induction rem generalizing k with
  | zero =>
      have hk_full : k = n := by omega
      rw [hk_full]
      prog_steps_block
      split
      · rename_i hAligned
        have hrem0 : (src + BitVec.ofNat 64 n) - (src + BitVec.ofNat 64 n) = BitVec.ofNat 64 0 := by simp
        have hx5_0 : (dst + BitVec.ofNat 64 n) &&& 7#64 = BitVec.ofNat 64 0 := LawfulBEq.eq_of_beq hAligned
        rw [hrem0, hx5_0]
        prog_steps_block
        rw [show (0#64 : BitVec 64) >>> 3 = 0#64 from rfl]
        simpa only [Nat.add_zero, Nat.zero_mul, Nat.zero_div] using
          memmove_wp_fwd_words_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv 0 n 0 0 hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · prog_steps_block
        prog_branch_true by simp
        exact memmove_wp_ret hRet
  | succ r ih =>
      prog_steps_block
      split
      · rename_i hAligned
        have hrem_bv : (src + BitVec.ofNat 64 n) - (src + BitVec.ofNat 64 k) = BitVec.ofNat 64 (r + 1) := by
          have h := sub_add_ofNat_eq src (n := n) (k := k) (by omega)
          rw [show n - k = r + 1 by omega] at h; exact h
        have hx5_0 : (dst + BitVec.ofNat 64 k) &&& 7#64 = BitVec.ofNat 64 0 := LawfulBEq.eq_of_beq hAligned
        rw [hrem_bv, hx5_0]
        prog_steps_block
        rw [lsr3_ofNat_eq (rem := r + 1) (by omega), and_not7_ofNat_eq (rem := r + 1) (by omega)]
        simpa only [Nat.zero_mul, Nat.add_zero] using
          memmove_wp_fwd_words_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv ((r + 1) / 8) k 0 (r + 1) hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · prog_steps_block
        prog_branch_false by
          rw [Bool.eq_false_iff]; intro hEq
          have hk_eq := (add_ofNat_eq_iff src (by omega) hn_lt).mp (LawfulBEq.eq_of_beq hEq); omega
        prog_steps_block
        obtain ⟨_, hLd, hSt⟩ := hStep1 k (by omega)
        refine hLd rfl ?_
        prog_steps_block
        refine hSt rfl rfl ?_
        prog_term
        rw [bv64_add_ofNat dst k 1, bv64_add_ofNat src k 1]
        exact ih (k + 1) (by omega)

public section

/-- Generic forward copy loop proof (Block 3, `+0x038`) parameterized by `Inv : Nat → SepProp`. -/
theorem memmove_wp_fwd_generic {dst src par : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (hn_lt : n < 2 ^ 64)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 P envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv 0 ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 3
        [.int .w64 dst,
         .int .w64 par,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 src,
         .int .w64 (src - BitVec.ofNat 64 n)] := by
  prog_steps_block
  split
  · prog_steps_block
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      memmove_wp_fwd_tail_enter_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (post := post) (tailPost := tailPost) (onExit := onExit)
        Inv 0 n hn_lt (by omega) hStep1 hRet
  · prog_steps_block
    rw [memmove_src_end src (BitVec.ofNat 64 n)]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      memmove_wp_fwd_head_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (post := post) (tailPost := tailPost) (onExit := onExit)
        Inv n 0 hn_lt (by omega) hStep1 hStep8 hRet

end -- public section

private theorem memmove_wp_bwd_bytes_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : rem ≤ n)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv rem ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 18
        [.int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 src] := by
  induction rem with
  | zero =>
      prog_steps_block
      exact memmove_wp_ret hRet
  | succ r ih =>
      prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro hcmp
        have heq : BitVec.ofNat 64 (r + 1) = 0#64 := LawfulBEq.eq_of_beq hcmp
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      prog_steps_block
      have hsub1 : BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := bv64_sub_one_ofNat (n := r)
      obtain ⟨_, hLd, hSt⟩ := hStep1 r hrem_le
      refine hLd (by change src + (BitVec.ofNat 64 (r + 1) - 1#64) = _; rw [hsub1]) ?_
      prog_steps_block
      refine hSt (by change dst + (BitVec.ofNat 64 (r + 1) - 1#64) = _; rw [hsub1]) rfl ?_
      prog_term
      rw [hsub1]
      exact ih (by omega)

private theorem memmove_wp_bwd_words_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (words remOrig : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : remOrig ≤ n) (hw_le : remOrig % 8 + words * 8 ≤ remOrig)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 P envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv (remOrig % 8 + words * 8) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 25
        [.int .w64 (BitVec.ofNat 64 (remOrig % 8 + words * 8)),
         .int .w64 (BitVec.ofNat 64 (remOrig % 8)),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 remOrig),
         .int .w64 src] := by
  induction words with
  | zero =>
      prog_steps_block
      prog_branch_false by simp
      prog_steps_block
      rw [and_7_ofNat_eq remOrig]
      simpa only [Nat.zero_mul, Nat.add_zero] using
        memmove_wp_bwd_bytes_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
          (post := post) (tailPost := tailPost) (onExit := onExit)
          Inv (remOrig % 8) hn_lt (by omega) hStep1 hRet
  | succ w ih =>
      prog_steps_block
      prog_branch_true by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      rw [bv64_sub_eight_ofNat (a := remOrig % 8) (b := w)]
      prog_steps_block
      obtain ⟨_, hLd, hSt⟩ := hStep8 (remOrig % 8 + w * 8) (remOrig % 8 + (w + 1) * 8) (by omega) (by omega)
      refine hLd rfl ?_
      prog_steps_block
      refine hSt rfl rfl ?_
      prog_term
      exact ih (by omega)

private theorem memmove_wp_bwd_tail_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : rem ≤ n)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 P envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv rem ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 20
        [.int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 src] := by
  induction rem with
  | zero =>
      prog_steps_block
      split
      · prog_steps_block
        simpa only [Nat.zero_mod, Nat.zero_mul, Nat.add_zero] using
          memmove_wp_bwd_words_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv 0 0 hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · prog_steps_block
        exact memmove_wp_ret hRet
  | succ r ih =>
      prog_steps_block
      split
      · prog_steps_block
        have hdiv_mod : (r + 1) % 8 + ((r + 1) / 8) * 8 = r + 1 := by omega
        rw [and_7_ofNat_eq (r + 1)]
        simpa only [hdiv_mod] using
          memmove_wp_bwd_words_generic (P := P) (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv ((r + 1) / 8) (r + 1) hn_lt hrem_le (by omega) hStep1 hStep8 hRet
      · rw [bv64_sub_one_ofNat (n := r)]
        prog_steps_block
        prog_branch_false by
          rw [Bool.eq_false_iff]; intro hcmp
          have heq : BitVec.ofNat 64 (r + 1) = 0#64 := LawfulBEq.eq_of_beq hcmp
          have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
        prog_steps_block
        obtain ⟨_, hLd, hSt⟩ := hStep1 r hrem_le
        refine hLd rfl ?_
        prog_steps_block
        refine hSt rfl rfl ?_
        prog_term
        exact ih (by omega)

public section

/-- Generic backward copy loop proof (Block 17, `+0x0bc`) parameterized by `Inv : Nat → SepProp`. -/
theorem memmove_wp_bwd_generic {dst src par : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (hn_lt : n < 2 ^ 64)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 P envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 P envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv n ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 17
        [.int .w64 par,
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 src] := by
  prog_steps_block
  split
  · exact memmove_wp_bwd_tail_generic Inv n hn_lt (Nat.le_refl _) hStep1 hStep8 hRet
  · exact memmove_wp_bwd_bytes_generic Inv n hn_lt (Nat.le_refl _) hStep1 hRet

/-! ## 4. Disjoint-Buffer Forward & Backward Instantiations -/

/-- Block 3 (`+0x038`): forward disjoint copy (unaligned byte loop or aligned 8-byte word loop). -/
theorem memmove_wp_fwd_disj {dq : Dfrac} {dst src par : BitVec 64}
    {srcBs : List (BitVec 8)}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hRet : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) ⊢ post [.int .w64 dst]) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 3
        [.int .w64 dst,
         .int .w64 par,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 src,
         .int .w64 (src - BitVec.ofNat 64 srcBs.length)] := by
  rw [memmoveDstPrefix_zero dst srcBs]
  refine memmove_wp_fwd_generic (fun k => MemmoveDstPrefix dst srcBs k ∗ ptsTo src dq srcBs)
    hn_lt ?_ ?_ (by rw [memmoveDstPrefix_full]; exact hRet)
  · intro k hbnd
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice srcBs k 1), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_v5 (w := .w8) hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_fwd_store_uninit (w := .w8) hAddr hVal hdst_bound (by dsimp [MemW.bytes]; omega) hCont
  · intro k hbnd
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice srcBs k 8), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_v5 (w := .w64) hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_fwd_store_uninit (w := .w64) hAddr hVal hdst_bound (by dsimp [MemW.bytes]; omega) hCont

/-- Block 17 (`+0x0bc`): backward disjoint copy (aligned 8-byte word loop or unaligned byte loop). -/
theorem memmove_wp_bwd_disj {dq : Dfrac} {dst src par : BitVec 64}
    {srcBs : List (BitVec 8)}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hRet : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) ⊢ post [.int .w64 dst]) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg
        memmove_l2 ab post tailPost onExit 17
        [.int .w64 par,
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 src] := by
  rw [dstSuffix_full dst srcBs]
  refine memmove_wp_bwd_generic (fun rem => DstSuffix dst srcBs rem ∗ ptsTo src dq srcBs)
    hn_lt ?_ ?_ (by rw [dstSuffix_zero]; exact hRet)
  · intro r hbnd
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice srcBs r 1), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_v5 (w := .w8) hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_bwd_store_uninit (w := .w8) hAddr hVal hdst_bound hbnd rfl hCont
  · intro r0 r1 hr1 hsub
    have hbnd : r0 + 8 ≤ srcBs.length := by omega
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice srcBs r0 8), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_v5 (w := .w64) hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_bwd_store_uninit (w := .w64) hAddr hVal hdst_bound hr1 hsub hCont

end -- public section

end GenericLoops

end VerifiedLibraries.MuslRust
