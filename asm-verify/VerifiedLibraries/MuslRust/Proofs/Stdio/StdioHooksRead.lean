/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core
import VerifiedLibraries.MuslRust.Generated.StdioReadDecomp

/-!
# Musl `__stdio_read` Hook (`VerifiedLibraries.MuslRust.Proofs.Stdio.StdioHooksRead`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl `__stdio_read` (`stdio_readAtom`):
- Single-byte `SYS_read` (`rb.x2 = 1#64`): `stdio_read_single_generic_sym_ok`,
  `stdio_read_single_stdin_interactive_sym_ok`, `stdio_read_single_file_sym_ok`
- Multi-byte 2-segment `SYS_readv` (`2 ≤ rb.x2.toNat`): `stdio_read_readv_generic_sym_ok`,
  `stdio_read_readv_stdin_interactive_sym_ok`, `stdio_read_readv_file_sym_ok`

Note: `stdioReadCtx` and `StdioReadPlacement` live inside `namespace VerifiedLibraries.MuslRust.StdioHooks`
so they do not collide with `VerifiedLibraries.MuslRust.StdioReadPlacement` in `FileInv.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.StdioHooks

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4 VerifiedLibraries.MuslRust.Interactive

/-! ## 1. Public Context & Placement Predicate -/

public section

/-- Persistent code context for musl `__stdio_read` (`stdio_readAtom`) and `__syscall_ret`. -/
@[expose] def stdioReadCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdio_readAtom pl ∗ CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStdioReadCtx (pl : LinkPlacement) :
    SepPersistent (stdioReadCtx pl) := by unfold stdioReadCtx; infer_instance

/-- Placement hypotheses for musl `__stdio_read` (`stdio_readAtom`). -/
@[expose] def StdioReadPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdio_read" = pl.atomAddr stdio_readAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt stdio_readAtom.id 0x50 = none ∧
  pl.veneerAt stdio_readAtom.id 0xa0 = none

end -- public section

/-! ## 2. Private Shared Helpers & V5 Lowering Harness -/

private theorem sepNoTpidr_ptsToU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) : SepNoTpidr (ptsToU64 a dq v) := by
  unfold ptsToU64; infer_instance

private theorem sepNoTpidr_ptsToU32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) : SepNoTpidr (ptsToU32 a dq v) := by
  unfold ptsToU32; infer_instance

private def syscallRetOkV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 1
    (fun xs => match xs with | [r] => ⌜r < syscallErrThreshold⌝ | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [r], [rv] => ⌜rv = r⌝ | _, _ => ⌜False⌝)

private theorem ptsTo_iovec2_join (base a0 a1 b0 b1 : BitVec 64) :
    (ptsTo base .full (leBytes64 a0) ∗ ptsTo (base + 8#64) .full (leBytes64 a1) ∗
     ptsTo (base + 16#64) .full (leBytes64 b0) ∗ ptsTo (base + 24#64) .full (leBytes64 b1)) =
      ptsTo base .full ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) := by
  have h1 : (ptsTo base .full (leBytes64 a0) ∗ ptsTo (base + 8#64) .full (leBytes64 a1)) =
      ptsTo base .full (leBytes64 a0 ++ leBytes64 a1) := by
    simpa [leBytes64_len] using (@ptsTo_append base .full (leBytes64 a0) (leBytes64 a1) (by simp)).symm
  have h2 : (ptsTo (base + 16#64) .full (leBytes64 b0) ∗ ptsTo (base + 24#64) .full (leBytes64 b1)) =
      ptsTo (base + 16#64) .full (leBytes64 b0 ++ leBytes64 b1) := by
    have hA : base + 16#64 + 8#64 = base + 24#64 := by bv_omega
    simpa [leBytes64_len, hA] using (@ptsTo_append (base + 16#64) .full (leBytes64 b0) (leBytes64 b1) (by simp)).symm
  have h3 : (ptsTo base .full (leBytes64 a0 ++ leBytes64 a1) ∗
      ptsTo (base + 16#64) .full (leBytes64 b0 ++ leBytes64 b1)) =
      ptsTo base .full ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) := by
    simpa [leBytes64_len] using
      (@ptsTo_append base .full (leBytes64 a0 ++ leBytes64 a1) (leBytes64 b0 ++ leBytes64 b1) (by simp)).symm
  rw [← h3, ← h1, ← h2]; exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem iovec2_bytes_len (a0 a1 b0 b1 : BitVec 64) :
    ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)).length = 32 := by simp

private theorem iovec2_bytes_ne_nil (a0 a1 b0 b1 : BitVec 64) :
    ((leBytes64 a0 ++ leBytes64 a1) ++ (leBytes64 b0 ++ leBytes64 b1)) ≠ [] := by
  intro h; have hlen := iovec2_bytes_len a0 a1 b0 b1; rw [h] at hlen; simp at hlen

private theorem stdioRead_ab0_ne_zero {ab : AllocaId → BitVec 64}
    (h : MuslFrameChunksAbLayout 80 112 stdioRead_hints.chunks ab) : ab 0 ≠ 0#64 :=
  h.alloca_ne_zero 0 (by decide) (by decide)

private theorem stdioRead_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hVen50 : pl.veneerAt stdio_readAtom.id 0x50 = none)
    (hVenA0 : pl.veneerAt stdio_readAtom.id 0xa0 = none) :
    ctx ⊢ AtomVeneersLoaded stdio_readAtom pl := by
  refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  cases hr with
  | head => exact hVen50
  | tail _ h =>
    cases h with
    | head => exact hVenA0
    | tail _ h => cases h

private theorem ptsTo_pair64_split (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) =
      (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) := by
  simpa [ptsToU64, leBytes64_len] using @ptsTo_append addr dq (leBytes64 v0) (leBytes64 v1) (by simp)

private theorem ptsTo_cons_split (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = (ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest) := by
  have h := @ptsTo_append addr dq [b] rest (by simp; omega)
  simpa using h

private theorem reclaim_ab0_iovec2 (base a0 a1 b0 b1 : BitVec 64) :
    (ptsTo base .full (Val.encodeLE .w64 (.int .w64 a0)) ∗
     ptsTo (base + 8#64) .full (Val.encodeLE .w64 (.int .w64 a1)) ∗
     ptsTo (base + 16#64) .full (Val.encodeLE .w64 (.int .w64 b0)) ∗
     ptsTo (base + 24#64) .full (Val.encodeLE .w64 (.int .w64 b1))) ⊢
      |==> ptsToUninit base 32 := by
  dsimp only [Val.encodeLE, Val.as64]
  rw [ptsTo_iovec2_join]
  exact stackFrame_ptsTo_to_uninit_len (iovec2_bytes_len a0 a1 b0 b1)

private theorem reclaim_ab0_iovec2_le (base a0 a1 b0 b1 : BitVec 64) :
    (ptsTo base .full (leBytes64 a0) ∗ ptsTo (base + 8#64) .full (leBytes64 a1) ∗
     ptsTo (base + 16#64) .full (leBytes64 b0) ∗ ptsTo (base + 24#64) .full (leBytes64 b1)) ⊢
      |==> ptsToUninit base 32 := by
  rw [ptsTo_iovec2_join]
  exact stackFrame_ptsTo_to_uninit_len (iovec2_bytes_len a0 a1 b0 b1)

private theorem ofNat_pos_ule_zero_false {n : Nat} (hPos : 0 < n) (hMax : n ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 n).ule 0#64 = false := by
  have hLt : n < 2 ^ 64 := by change n ≤ 0x7ffff000 at hMax; omega
  rw [BitVec.ule]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; omega

private theorem ofNat_ule_of_le {m n : Nat} (hle : m ≤ n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ule (BitVec.ofNat 64 n) = true := by
  rw [BitVec.ule]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt hn]; omega

private theorem ofNat_gt_ule_false {m n : Nat} (hgt : n < m) (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 m).ule (BitVec.ofNat 64 n) = false := by
  rw [BitVec.ule]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

private theorem interactiveReadv2Step_shape (avail : List (BitVec 8)) (queue : List (List (BitVec 8))) (l0 l1 : Nat) :
    let res := interactiveReadv2Step avail queue l0 l1
    res.1.length ≤ l0 ∧ res.2.1.length ≤ l1 ∧ (res.2.1 ≠ [] → res.1.length = l0) := by
  unfold interactiveReadv2Step
  dsimp only []
  have h0 := interactiveReadStep_len_le avail queue l0
  split
  · refine ⟨h0, by simp, fun h => False.elim (h rfl)⟩
  · have h1 := interactiveReadStep_len_le (interactiveReadStep avail queue l0).2.1
      (interactiveReadStep avail queue l0).2.2 l1
    dsimp only []
    exact ⟨h0, h1, fun _ => by omega⟩

private theorem ofNat_pos_sle_zero_false {n : Nat} (hPos : 0 < n) (hMax : n ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 n).sle 0#64 = false := by
  have hLt : n < 2 ^ 63 := by change n ≤ 0x7ffff000 at hMax; omega
  rw [BitVec.sle]
  simp only [decide_eq_false_iff_not, Int.not_le, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hMod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hMod]; split <;> omega

private theorem stdioRead_fixed_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) (preBody : SepProp) (postBody : BitVec 64 → SepProp)
    [SepNoTpidr preBody] [∀ r0, SepNoTpidr (postBody r0)]
    (hpl : StdioReadPlacement pl) (envCtx : Arm64EnvCtx)
    (hCall0 : ∀ spec, envCtx.calls 0 3 spec → spec = syscallRetOkV4Spec)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ stdioRead_hints.svcCalls → desc.exiting = false →
      envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (stdioReadCtx pl ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              svcSpec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
    (hWp : ∀ tp ab, MuslFrameChunksAbLayout 80 112 stdioRead_hints.chunks ab →
      (preBody ∗ allocaRes stdioRead_l2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdioRead_l2 ab
          (fun rets => |==> (allocaRes stdioRead_l2.allocas ab ∗
            matchGprList 1 rets fun rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝))
          (fun rets => |==> (allocaRes stdioRead_l2.allocas ab ∗
            matchGprList 1 rets fun rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝))
          (fun out _ => onExit out) [.int .w64 rb0.x0, .int .w64 rb0.x1, .int .w64 rb0.x2]) :
    ∀ cap, rb0.sp.toNat % 16 = 0 → 112 ≤ cap →
      Reaches onExit (pl.symAddr "__stdio_read")
        (stdioReadCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ preBody)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗ postBody rb'.x0) := by
  rcases hpl with ⟨hsym, hsymRet, hVen50, hVenA0⟩
  rw [hsym]
  intro cap hsp hcap
  let fnPreFn : List (BitVec 64) → SepProp
    | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ preBody
    | _ => ⌜False⌝
  let fnPostFn : List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun _ rs => match rs with | [r0] => postBody r0 | _ => ⌜False⌝
  haveI : ∀ xs, SepNoTpidr (fnPreFn xs) := fun xs => by
    dsimp only [fnPreFn]; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> infer_instance
  have hPostNT : ∀ xs rs, SepNoTpidr (fnPostFn xs rs) := fun _ rs => by
    dsimp only [fnPostFn]; rcases rs with _ | ⟨_, _ | _⟩ <;> infer_instance
  let fnV4 : V4CallSpec SepProp := mkV4GprSpec 7 3 1 fnPreFn fnPostFn
  haveI : ∀ args rets, SepNoTpidr (fnV4.post args rets) := fun args rets => by
    dsimp only [fnV4, mkV4GprSpec]
    exact @sepNoTpidr_matchGprList 3 args _ (fun xs => @sepNoTpidr_matchGprList 1 rets (fnPostFn xs) (hPostNT xs))
  have hSyscallRet : AbiCallOk onExit (pl.symAddr "__syscall_ret") (stdioReadCtx pl) syscallRetOkSpec :=
    AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hsymRet)
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit stdio_readAtom pl (stdioReadCtx pl)
    muslCcTable cc3_1 stdioRead_hints stdioRead_l1 envCtx 32 (fun _ => 32)
    rfl (fun _ h => h) (sepConj_elim_left _ _) (stdioRead_veneers_loaded hVen50 hVenA0) stdioRead_cert1
    (by intro d hd; simp only [stdioRead_hints, List.mem_singleton] at hd; subst hd; exact Nat.le_refl 32)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [stdioRead_hints, List.mem_singleton] at hMem; subst hMem
      have hCcEq : calleeCc = cc1_1 := by
        have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl; rw [hLk] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq; have hSpecEq := hCall0 spec hCall; subst hSpecEq
      exact ⟨by simp [LinkPlacement.isUndefWeakTarget], by
        simpa [LinkPlacement.resolveTarget] using abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
          (fun _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList, syscallRetOkSpec, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [syscallRetOkV4Spec, mkV4GprSpec, matchGprList, syscallRetOkSpec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
          hSyscallRet⟩)
    (hStackBound := by decide)
    (hSvcCalls := hSvcCalls)
    (hSvcExiting := by
      intro desc _ hMem hEx; simp only [stdioRead_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;> simp at hEx)
  have hLower := Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased (stdioReadCtx pl) (instSepPersistentStdioReadCtx pl)
      stdioRead_l1 stdioRead_l2 L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h) stdioRead_cert2)
    (hLower := hL1)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := fnV4) fun tp args ab hAlloca => by
    refine matchGprList_sep_elim3 (Q := fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stdioRead_l2 ab
      (fun rets => |==> (allocaRes stdioRead_l2.allocas ab ∗ fnV4.post a rets))
      (fun rets => |==> (allocaRes stdioRead_l2.allocas ab ∗ fnV4.post a rets)) (fun out _ => onExit out) a) fun x0 x1 x2 => ?_
    dsimp only [fnPreFn]; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_; subst hx0; subst hx1; subst hx2
    simpa only [fnV4, mkV4GprSpec, fnPostFn, matchGprList] using hWp tp ab hAlloca
  rw [AbiCallOk.def_iff] at hOk
  refine Reaches.conseq ?_ (fun _ => by dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPostFn, readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl) (hOk rb0 cap hsp hcap)
  dsimp only [V4CallSpec.toAbiSpec, fnV4, mkV4GprSpec, matchGprList, fnPreFn, readCallConvArgs, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)))

/-! ## 3. Single-Byte `SYS_read` (`rb.x2 = 1#64`) Theorems -/

public section

/-- Generic single-byte (`rb.x2 = 1#64`) `SYS_read` theorem for musl `__stdio_read`. -/
theorem stdio_read_single_generic_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqBufMeta dqFd : Dfrac} {flagsOld fdW32 : BitVec 32} {rposOld rendOld fBuf fBufSize : BitVec 64}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp} {chunk : MachineRegs → List (BitVec 8)}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64)
    (hchunk_le : ∀ rb, Φ rb → (chunk rb).length ≤ fBufSize.toNat ∧ (chunk rb).length ≤ MAX_RW_COUNT)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → rSvc.x8 = SYS_READ → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 = fBuf → rSvc.x2 = fBufSize →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := BitVec.ofNat 64 (chunk rb).length } ∗
          ptsTo fBuf .full (chunk rb) ∗
          ptsToUninit (fBuf + BitVec.ofNat 64 (chunk rb).length) (fBufSize.toNat - (chunk rb).length) ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x2 = 1#64 ∧ Φ rb⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
           ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb)
        post := fun rb rb' =>
          match chunk rb with
          | [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
             ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ Q rb)
          | b :: rest => ⌜rb'.x0 = 1#64⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b :: rest).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
             ptsTo rb.x1 .full [b] ∗ ptsTo fBuf .full (b :: rest) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b :: rest).length) (fBufSize.toNat - (b :: rest).length) ∗ Q rb) } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only []
  refine Reaches.mono_pre (P' := ⌜rb0.x2 = 1#64 ∧ Φ rb0⌝ ∗
    (stdioReadCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
      (ptsToU32 rb0.x0 .full flagsOld ∗
       ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
       ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
       ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗
       ptsToUninit rb0.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx2, hPhi⟩ => ?_)
  haveI := sepNoTpidr_ptsToU32 rb0.x0 .full flagsOld
  haveI := sepNoTpidr_ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32)
  haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32
  let readV4 : V4CallSpec SepProp := mkV4GprSpec 9 4 1
    (fun xs => match xs with
      | [nr, a0, a1, a2] => ⌜nr = SYS_READ ∧ a0 = fdW32.signExtend 64 ∧ a1 = fBuf ∧ a2 = fBufSize⌝ ∗
          ptsToUninit fBuf fBufSize.toNat ∗ P rb0
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [rv] => ⌜rv = BitVec.ofNat 64 (chunk rb0).length⌝ ∗ ptsTo fBuf .full (chunk rb0) ∗
          ptsToUninit (fBuf + BitVec.ofNat 64 (chunk rb0).length) (fBufSize.toNat - (chunk rb0).length) ∗ Q rb0
      | _ => ⌜False⌝)
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetOkV4Spec).withCall 2 9 readV4
  let preBody : SepProp :=
    ptsToU32 rb0.x0 .full flagsOld ∗
    ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
    ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
    ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗
    ptsToUninit rb0.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0
  let postBody : BitVec 64 → SepProp := fun r0 =>
    match chunk rb0 with
    | [] => ⌜r0 = 0#64⌝ ∗ (ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32) ∗
        ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb0.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)
    | b :: rest => ⌜r0 = 1#64⌝ ∗ (ptsToU32 rb0.x0 .full flagsOld ∗
        ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b :: rest).length)) ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb0.x1 .full [b] ∗ ptsTo fBuf .full (b :: rest) ∗
        ptsToUninit (fBuf + BitVec.ofNat 64 (b :: rest).length) (fBufSize.toNat - (b :: rest).length) ∗ Q rb0)
  haveI : SepNoTpidr preBody := by dsimp only [preBody]; infer_instance
  haveI : ∀ r0, SepNoTpidr (postBody r0) := fun r0 => by dsimp only [postBody]; cases chunk rb0 <;> infer_instance
  refine stdioRead_fixed_run (onExit := onExit) rb0 preBody postBody hpl envCtx
    (fun _ hCall => by rcases hCall with ⟨hS, _, _⟩ | ⟨_, _, rfl⟩ | hOld; cases hS; rfl; cases hOld)
    (fun desc spec hMem _ hCall pc0 rSvc tp0 hAl => by
      simp only [stdioRead_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · rcases hCall with ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | hOld
        · cases hS
        · cases hS
        · cases hOld
      · rcases hCall with ⟨_, _, rfl⟩ | ⟨hS, _, _⟩ | hOld
        · dsimp only [readV4, mkV4GprSpec, matchGprList, List.map, Arm64Loc.readMachineRegs]
          refine Reaches.mono_pre (P' := ⌜rSvc.x8 = SYS_READ ∧ rSvc.x0 = fdW32.signExtend 64 ∧ rSvc.x1 = fBuf ∧ rSvc.x2 = fBufSize⌝ ∗
            (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rSvc ∗ ptsToUninit fBuf fBufSize.toNat ∗
              P rb0 ∗ stdioReadCtx pl ∗ tpidrOwn .discarded tp0)) (by sep_perm) (Reaches.pure_left fun ⟨hNr, hA0, hA1, hA2⟩ => ?_)
          refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
            (Reaches.frame (R := stdioReadCtx pl ∗ tpidrOwn .discarded tp0) (hsvc pc0 rb0 rSvc hAl hPhi hNr hA0 hA1 hA2))
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
          refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0)
            (Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (chunk rb0).length))))
          exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := BitVec.ofNat 64 (chunk rb0).length })
            (pure_sepConj_intro_left rfl (Entails.trans (by sep_perm) (sepConj_elim_left _ (stdioReadCtx pl)))))
        · cases hS
        · cases hOld)
    (fun tp ab hAlloca => by
      dsimp only [preBody]
      rw [ptsTo_pair64_split (rb0.x0 + 0x58#64) dqBufMeta fBuf fBufSize]
      have hA58 : rb0.x0 + 0x58#64 + 8#64 = rb0.x0 + 0x60#64 := by bv_omega
      rw [hA58]
      prog_enter
      prog_alloca_split (ab 0) into [8, 8, 8, 8]
      prog_steps
      have hBzFalse : (fBufSize == 0#64) = false := beq_eq_false_iff_ne.mpr hbufsz_pos
      simp only [hBzFalse, Bool.false_eq_true, ↓reduceIte]
      prog_branch_true by rw [hx2]; rfl
      prog_steps
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
        (argBvs := [SYS_READ, fdW32.signExtend 64, fBuf, fBufSize])
        (hArgs := by simp [envGetList, envGet, SYS_READ]) (hLen := rfl)
        (F := ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 fBuf)) ∗
              ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (rb0.x2 - 1#64))) ∗
              ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 fBufSize)) ∗
              ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 rb0.x1)) ∗
              ptsToU32 rb0.x0 .full flagsOld ∗
              ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
              ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize ∗
              ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗ ptsToUninit rb0.x1 1 ∗
              ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp)
        (by exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl⟩ Entails.rfl))) ?_
      intro rv1; dsimp only []; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hRv1 => ?_; subst hRv1
      have hChunkLt : BitVec.ofNat 64 (chunk rb0).length < syscallErrThreshold :=
        ofNat_lt_syscallErrThreshold (hchunk_le rb0 hPhi).2
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
        (argBvs := [BitVec.ofNat 64 (chunk rb0).length])
        (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
        (F := ptsTo fBuf .full (chunk rb0) ∗
              ptsToUninit (fBuf + BitVec.ofNat 64 (chunk rb0).length) (fBufSize.toNat - (chunk rb0).length) ∗ Q rb0 ∗
              ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 fBuf)) ∗
              ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (rb0.x2 - 1#64))) ∗
              ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 fBufSize)) ∗
              ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 rb0.x1)) ∗
              ptsToU32 rb0.x0 .full flagsOld ∗
              ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
              ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize ∗
              ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗ ptsToUninit rb0.x1 1 ∗
              ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp)
        (pure_sepConj_intro_left hChunkLt (by sep_perm)) ?_
      intro rv2; dsimp only []
      refine pure_sepConj_elim_left fun hRv2 => ?_; subst hRv2
      prog_steps
      have hMax : (chunk rb0).length ≤ MAX_RW_COUNT := (hchunk_le rb0 hPhi).2
      have hRecl := reclaim_ab0_iovec2 (ab 0) rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize
      dsimp only [postBody]
      cases hCh : chunk rb0 with
      | nil =>
        rw [hCh] at hMax
        prog_branch_true by rfl
        prog_steps
        dsimp only [allocaRes, allocaResAux, stdioRead_l2, matchGprList]
        rw [ptsTo_nil, ptsTo_pair64_split (rb0.x0 + 88#64) dqBufMeta fBuf fBufSize, hA58]
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        have hFlags : Val.encodeLE .w32 (.int .w32 (flagsOld ||| if (!(0#64 == 0#64)) = true then 32#32 else 16#32)) =
            leBytes32 (flagsOld ||| 0x10#32) := by simp [Val.encodeLE, Val.asInt]
        rw [hFlags]
        refine Entails.trans (Q :=
          (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 rb0.x1)) ∗
           ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (rb0.x2 - 1#64))) ∗
           ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 fBuf)) ∗
           ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 fBufSize))) ∗
          ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
           (⌜True⌝ ∗ ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32) ∗
            ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
            ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize ∗
            ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗
            ptsToUninit rb0.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)))
          (Entails.trans (by sep_perm)
            (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left trivial (by unfold ptsToU32; sep_perm)))))
          (Entails.trans (sepConj_mono_left _ hRecl) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
      | cons b rest =>
        rw [hCh] at hMax
        have hSleF : (BitVec.ofNat 64 (b :: rest).length).sle 0#64 = false :=
          ofNat_pos_sle_zero_false (by simp) hMax
        have hUleF : (BitVec.ofNat 64 (b :: rest).length).ule (rb0.x2 - 1#64) = false := by
          rw [hx2]; exact ofNat_pos_ule_zero_false (by simp) hMax
        have hA8 : rb0.x0 + 8#64 + 8#64 = rb0.x0 + 16#64 := by bv_omega
        have hDst : rb0.x1 + rb0.x2 + (-1#64) = rb0.x1 := by rw [hx2]; bv_omega
        have hRend : fBuf + (BitVec.ofNat 64 (b :: rest).length - (rb0.x2 - 1#64)) =
            fBuf + BitVec.ofNat 64 (b :: rest).length := by rw [hx2]; bv_omega
        prog_branch_false by exact hSleF
        prog_steps
        prog_branch_false by exact hUleF
        rw [ptsTo_pair64_split (rb0.x0 + 8#64) .full rposOld rendOld, hA8]
        rw [ptsTo_cons_split fBuf .full b rest (by change (b :: rest).length ≤ 0x7ffff000 at hMax; simp at hMax; omega)]
        have hUninitEq : ptsToUninit rb0.x1 1 = ptsToUninit (rb0.x1 + rb0.x2 + (-1#64)) 1 := by rw [hDst]
        rw [hUninitEq]
        prog_steps
        prog_branch_false by exact hBzFalse
        prog_steps
        dsimp only [allocaRes, allocaResAux, stdioRead_l2, matchGprList]
        have hReclLe := reclaim_ab0_iovec2_le (ab 0) rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize
        rw [ptsTo_pair64_split (rb0.x0 + 88#64) dqBufMeta fBuf fBufSize, hA58]
        rw [ptsTo_pair64_split (rb0.x0 + 8#64) .full (fBuf + 1#64) (fBuf + BitVec.ofNat 64 (b :: rest).length), hA8]
        rw [hDst, hRend]
        have hRet : rb0.x2 = 1#64 := hx2
        refine Entails.trans (Q :=
          (ptsTo (ab 0) .full (leBytes64 rb0.x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (rb0.x2 - 1#64)) ∗
           ptsTo (ab 0 + 16#64) .full (leBytes64 fBuf) ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 fBufSize)) ∗
          ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
           (⌜rb0.x2 = 1#64⌝ ∗ ptsToU32 rb0.x0 .full flagsOld ∗
            (ptsToU64 (rb0.x0 + 8#64) .full (fBuf + 1#64) ∗
             ptsToU64 (rb0.x0 + 16#64) .full (fBuf + BitVec.ofNat 64 (b :: rest).length)) ∗
            (ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize) ∗
            ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗ ptsTo rb0.x1 .full [b] ∗
            (ptsTo fBuf .full [b] ∗ ptsTo (fBuf + 1#64) .full rest) ∗
            ptsToUninit (fBuf + BitVec.ofNat 64 (b :: rest).length) (fBufSize.toNat - (b :: rest).length) ∗ Q rb0)))
          (Entails.trans (by sep_perm)
            (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hRet (by unfold ptsToU64; sep_perm)))))
          (Entails.trans (sepConj_mono_left _ hReclLe) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    ) cap hsp hcap

/-- Single-byte (`rb.x2 = 1#64`) interactive `stdin` theorem for musl `__stdio_read`. -/
theorem stdio_read_single_stdin_interactive_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFd : Dfrac) (flagsOld : BitVec 32) (rposOld rendOld fBuf fBufSize : BitVec 64)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64) (hbufsz_max : fBufSize.toNat ≤ MAX_RW_COUNT)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadStep avail queue fBufSize.toNat
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x2 = 1#64 ∧ (closed &&& 1#3) = 0#3⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗
           stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          match chunk with
          | [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗
             stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
             channelTrace (evs ++ chunk.map .stdinByte))
          | b :: rest => ⌜rb'.x0 = 1#64⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b :: rest).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsTo rb.x1 .full [b] ∗ ptsTo fBuf .full (b :: rest) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b :: rest).length) (fBufSize.toNat - (b :: rest).length) ∗
             stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
             channelTrace (evs ++ chunk.map .stdinByte)) } := by
  intro res chunk avail' queue'
  have hLenLe : chunk.length ≤ fBufSize.toNat := interactiveReadStep_len_le avail queue fBufSize.toNat
  have h := stdio_read_single_generic_sym_ok (onExit := onExit) (pl := pl) (dqBufMeta := dqBufMeta) (dqFd := dqFd)
    (flagsOld := flagsOld) (fdW32 := 0#32) (rposOld := rposOld) (rendOld := rendOld) (fBuf := fBuf) (fBufSize := fBufSize)
    (Φ := fun _ => (closed &&& 1#3) = 0#3)
    (P := fun _ => stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
    (Q := fun _ => stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
      channelTrace (evs ++ chunk.map .stdinByte))
    (chunk := fun _ => chunk) hpl hbufsz_pos (fun _ _ => ⟨hLenLe, Nat.le_trans hLenLe hbufsz_max⟩)
    fun pc rb rSvc hAl hOpen hNr hA0 hA1 hA2 => by
      have hStep := Reaches.step_sys_read_stdin_interactive (onExit := onExit) (pc := pc) (rb := rSvc)
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := closed) (evs := evs) (allBytes := allBytes)
        hAl hNr (by rw [hA0]; decide) (by rw [hA2]; exact hbufsz_max) hOpen
        (fun hZ => by rw [hA2] at hZ; exact False.elim (hbufsz_pos (BitVec.eq_of_toNat_eq hZ)))
      dsimp only [] at hStep; dsimp only [chunk, avail', queue', res]
      exact Reaches.conseq (by rw [hA1, hA2]; sep_perm) (fun _ => by rw [hA1, hA2]; sep_perm) hStep
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (by dsimp only []; sep_perm) (fun _ => ?_) (h rb cap hsp hcap)
  dsimp only []
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  cases chunk <;> sep_perm

/-- Single-byte (`rb.x2 = 1#64`) `.localFile` theorem for musl `__stdio_read`. -/
theorem stdio_read_single_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFd dqFs : Dfrac) (flagsOld fdW32 : BitVec 32) (rposOld rendOld fBuf fBufSize : BitVec 64)
    (desc : FdEntry) (tree : FsTree) (inode : FsInode) (content : List (BitVec 8))
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64) (hbufsz_max : fBufSize.toNat ≤ MAX_RW_COUNT) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    let chunk := (content.drop desc.offset).take fBufSize.toNat
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x2 = 1#64 ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            tree.inodes desc.ino = some inode ∧ inode.content = .file content ∧
            desc.offset + fBufSize.toNat ≤ MAX_LFS_FILESIZE⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗
           fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
        post := fun rb rb' =>
          match chunk with
          | [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb.x1 1 ∗ ptsToUninit fBuf fBufSize.toNat ∗
             fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗ fsTreeOwn dqFs tree)
          | b :: rest => ⌜rb'.x0 = 1#64⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b :: rest).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb.x1 .full [b] ∗ ptsTo fBuf .full (b :: rest) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b :: rest).length) (fBufSize.toNat - (b :: rest).length) ∗
             fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗ fsTreeOwn dqFs tree) } := by
  intro fd chunk
  have hLenLe : chunk.length ≤ fBufSize.toNat := List.length_take_le _ _
  have h := stdio_read_single_generic_sym_ok (onExit := onExit) (pl := pl) (dqBufMeta := dqBufMeta) (dqFd := dqFd)
    (flagsOld := flagsOld) (fdW32 := fdW32) (rposOld := rposOld) (rendOld := rendOld) (fBuf := fBuf) (fBufSize := fBufSize)
    (Φ := fun _ => 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧ desc.kind = .localFile ∧
      desc.accMode.canRead = true ∧ tree.inodes desc.ino = some inode ∧ inode.content = .file content ∧
      desc.offset + fBufSize.toNat ≤ MAX_LFS_FILESIZE)
    (P := fun _ => fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
    (Q := fun _ => fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗ fsTreeOwn dqFs tree)
    (chunk := fun _ => chunk) hpl hbufsz_pos (fun _ _ => ⟨hLenLe, Nat.le_trans hLenLe hbufsz_max⟩)
    fun pc rb rSvc hAl ⟨hFd3, hFdLt, hKind, hRd, hIno, hCont, hLfs⟩ hNr hA0 hA1 hA2 => by
      have hFdTrunc : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by
        rw [hA0]; dsimp only [fd]; bv_solve
      have hStep := Reaches.step_sys_read_file_uninit (onExit := onExit) (pc := pc) (rb := rSvc)
        (fd := fd) (dqFs := dqFs) (desc := desc) (tree := tree) (inode := inode) (content := content)
        hAl hNr hFdTrunc hFd3 hFdLt hKind hRd hIno hCont (by rw [hA2]; exact hLfs)
        (by rw [hA2]; exact hbufsz_max) (fun hZ => by rw [hA2] at hZ; exact False.elim (hbufsz_pos hZ))
      dsimp only [] at hStep; dsimp only [chunk]
      exact Reaches.conseq (by rw [hA1, hA2]; sep_perm) (fun _ => by rw [hA1, hA2]; sep_perm) hStep
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) (h rb cap hsp hcap)
  · dsimp only []
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ (by sep_perm))))
  · dsimp only []
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases chunk <;> sep_perm

/-! ## 4. Multi-Byte 2-Segment `SYS_readv` (`2 ≤ rb.x2.toNat`) Theorems -/

/-- Generic multi-byte (`2 ≤ rb.x2.toNat`) 2-segment `SYS_readv` theorem for musl `__stdio_read`. -/
theorem stdio_read_readv_generic_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqBufMeta dqFd : Dfrac} {flagsOld fdW32 : BitVec 32} {rposOld rendOld fBuf fBufSize : BitVec 64}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp} {c0 c1 : MachineRegs → List (BitVec 8)}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64)
    (hshape : ∀ rb, Φ rb →
      (c0 rb).length ≤ rb.x2.toNat - 1 ∧ (c1 rb).length ≤ fBufSize.toNat ∧
      (c0 rb).length + (c1 rb).length ≤ MAX_RW_COUNT ∧ ((c1 rb) ≠ [] → (c0 rb).length = rb.x2.toNat - 1))
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → 2 ≤ rb.x2.toNat →
      rSvc.x8 = SYS_READV → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 ≠ 0#64 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT → rSvc.x2 = 2#64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
          ptsTo rSvc.x1 .full ((leBytes64 rb.x1 ++ leBytes64 (rb.x2 - 1#64)) ++ (leBytes64 fBuf ++ leBytes64 fBufSize)) ∗
          ptsToUninit rb.x1 (rb.x2.toNat - 1) ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := BitVec.ofNat 64 ((c0 rb).length + (c1 rb).length) } ∗
           ptsTo rSvc.x1 .full ((leBytes64 rb.x1 ++ leBytes64 (rb.x2 - 1#64)) ++ (leBytes64 fBuf ++ leBytes64 fBufSize)) ∗
           ptsTo rb.x1 .full (c0 rb) ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 (c0 rb).length) ((rb.x2.toNat - 1) - (c0 rb).length) ∗
           ptsTo fBuf .full (c1 rb) ∗
           ptsToUninit (fBuf + BitVec.ofNat 64 (c1 rb).length) (fBufSize.toNat - (c1 rb).length) ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜2 ≤ rb.x2.toNat ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧ Φ rb⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
           ptsToUninit rb.x1 rb.x2.toNat ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb)
        post := fun rb rb' =>
          match c0 rb, c1 rb with
          | [], [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
             ptsToUninit rb.x1 rb.x2.toNat ∗ ptsToUninit fBuf fBufSize.toNat ∗ Q rb)
          | b0 :: r0, [] => ⌜rb'.x0 = BitVec.ofNat 64 (b0 :: r0).length⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb.x1 .full (b0 :: r0) ∗
             ptsToUninit (rb.x1 + BitVec.ofNat 64 (b0 :: r0).length) (rb.x2.toNat - (b0 :: r0).length) ∗
             ptsToUninit fBuf fBufSize.toNat ∗ Q rb)
          | xs0, b1 :: r1 => ⌜rb'.x0 = rb.x2⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b1 :: r1).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb.x1 .full (xs0 ++ [b1]) ∗
             ptsTo fBuf .full (b1 :: r1) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b1 :: r1).length) (fBufSize.toNat - (b1 :: r1).length) ∗ Q rb) } := by
  rw [AbiCallOk.def_iff]
  intro rb0 cap hsp hcap; dsimp only []
  refine Reaches.mono_pre (P' := ⌜2 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ MAX_RW_COUNT ∧ Φ rb0⌝ ∗
    (stdioReadCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
      (ptsToU32 rb0.x0 .full flagsOld ∗
       ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
       ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
       ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗
       ptsToUninit rb0.x1 rb0.x2.toNat ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx2Ge, hx2Max, hPhi⟩ => ?_)
  haveI := sepNoTpidr_ptsToU32 rb0.x0 .full flagsOld
  haveI := sepNoTpidr_ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32)
  haveI := sepNoTpidr_ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32
  let iovBs := (leBytes64 rb0.x1 ++ leBytes64 (rb0.x2 - 1#64)) ++ (leBytes64 fBuf ++ leBytes64 fBufSize)
  let totalLen : BitVec 64 := BitVec.ofNat 64 ((c0 rb0).length + (c1 rb0).length)
  let readvV4 : V4CallSpec SepProp := mkV4GprSpec 9 4 1
    (fun xs => match xs with
      | [nr, a0, a1, a2] => ⌜nr = SYS_READV ∧ a0 = fdW32.signExtend 64 ∧ a1 ≠ 0#64 ∧ a2 = 2#64⌝ ∗
          ptsTo a1 .full iovBs ∗ ptsToUninit rb0.x1 (rb0.x2.toNat - 1) ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, _, a1, _], [rv] => ⌜rv = totalLen⌝ ∗ ptsTo a1 .full iovBs ∗ ptsTo rb0.x1 .full (c0 rb0) ∗
          ptsToUninit (rb0.x1 + BitVec.ofNat 64 (c0 rb0).length) ((rb0.x2.toNat - 1) - (c0 rb0).length) ∗
          ptsTo fBuf .full (c1 rb0) ∗
          ptsToUninit (fBuf + BitVec.ofNat 64 (c1 rb0).length) (fBufSize.toNat - (c1 rb0).length) ∗ Q rb0
      | _, _ => ⌜False⌝)
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetOkV4Spec).withCall 1 9 readvV4
  let preBody : SepProp :=
    ptsToU32 rb0.x0 .full flagsOld ∗
    ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
    ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
    ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗
    ptsToUninit rb0.x1 rb0.x2.toNat ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0
  let postBody : BitVec 64 → SepProp := fun r0 =>
    match c0 rb0, c1 rb0 with
    | [], [] => ⌜r0 = 0#64⌝ ∗ (ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32) ∗
        ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb0.x1 rb0.x2.toNat ∗ ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)
    | b0 :: r0_, [] => ⌜r0 = BitVec.ofNat 64 (b0 :: r0_).length⌝ ∗ (ptsToU32 rb0.x0 .full flagsOld ∗
        ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb0.x1 .full (b0 :: r0_) ∗
        ptsToUninit (rb0.x1 + BitVec.ofNat 64 (b0 :: r0_).length) (rb0.x2.toNat - (b0 :: r0_).length) ∗
        ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)
    | xs0, b1 :: r1 => ⌜r0 = rb0.x2⌝ ∗ (ptsToU32 rb0.x0 .full flagsOld ∗
        ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b1 :: r1).length)) ∗
        ptsTo (rb0.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
        ptsToU32 (rb0.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb0.x1 .full (xs0 ++ [b1]) ∗
        ptsTo fBuf .full (b1 :: r1) ∗
        ptsToUninit (fBuf + BitVec.ofNat 64 (b1 :: r1).length) (fBufSize.toNat - (b1 :: r1).length) ∗ Q rb0)
  haveI : SepNoTpidr preBody := by dsimp only [preBody]; infer_instance
  haveI : ∀ r0, SepNoTpidr (postBody r0) := fun r0 => by
    dsimp only [postBody]; cases c0 rb0 <;> cases c1 rb0 <;> infer_instance
  refine stdioRead_fixed_run (onExit := onExit) rb0 preBody postBody hpl envCtx
    (fun _ hCall => by rcases hCall with ⟨hS, _, _⟩ | ⟨_, _, rfl⟩ | hOld; cases hS; rfl; cases hOld)
    (fun desc spec hMem _ hCall pc0 rSvc tp0 hAl => by
      simp only [stdioRead_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · rcases hCall with ⟨_, _, rfl⟩ | ⟨hS, _, _⟩ | hOld
        · dsimp only [readvV4, mkV4GprSpec, matchGprList, List.map, Arm64Loc.readMachineRegs]
          refine Reaches.mono_pre (P' := ⌜rSvc.x8 = SYS_READV ∧ rSvc.x0 = fdW32.signExtend 64 ∧ rSvc.x1 ≠ 0#64 ∧ rSvc.x2 = 2#64⌝ ∗
            (ptsTo rSvc.x1 .full iovBs ∗ (codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rSvc ∗
              ptsToUninit rb0.x1 (rb0.x2.toNat - 1) ∗ ptsToUninit fBuf fBufSize.toNat ∗
              P rb0 ∗ stdioReadCtx pl ∗ tpidrOwn .discarded tp0)))
            (by sep_perm) (Reaches.pure_left fun ⟨hNr, hA0, hNe, hA2⟩ => ?_)
          refine Reaches_ptsTo_va_bound (iovec2_bytes_ne_nil rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize) fun hVa => ?_
          rw [iovec2_bytes_len] at hVa
          refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
            (Reaches.frame (R := stdioReadCtx pl ∗ tpidrOwn .discarded tp0)
              (hsvc pc0 rb0 rSvc hAl hPhi hx2Ge hNr hA0 hNe hVa hA2))
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
          refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0)
            (Entails.trans ?_ (sepExists_intro _ totalLen)))
          exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := totalLen })
            (pure_sepConj_intro_left rfl (Entails.trans (by sep_perm) (sepConj_elim_left _ (stdioReadCtx pl)))))
        · cases hS
        · cases hOld
      · rcases hCall with ⟨hS, _, _⟩ | ⟨hS, _, _⟩ | hOld
        · cases hS
        · cases hS
        · cases hOld)
    (fun tp ab hAlloca => by
      dsimp only [preBody]
      have hAbNe : ab 0 ≠ 0#64 := stdioRead_ab0_ne_zero hAlloca
      have hA58 : rb0.x0 + 0x58#64 + 8#64 = rb0.x0 + 0x60#64 := by bv_omega
      have hBzFalse : (fBufSize == 0#64) = false := beq_eq_false_iff_ne.mpr hbufsz_pos
      have hx2Ne1 : (rb0.x2 == 1#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; rw [h] at hx2Ge; simp at hx2Ge
      have hx2Split : rb0.x2.toNat = (rb0.x2.toNat - 1) + 1 := by omega
      have hUbufSplit : ptsToUninit rb0.x1 rb0.x2.toNat =
          (ptsToUninit rb0.x1 (rb0.x2.toNat - 1) ∗ ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1) := by
        have h := ptsToUninit_split rb0.x1 (rb0.x2.toNat - 1) 1 (by change rb0.x2.toNat ≤ 0x7ffff000 at hx2Max; omega)
        rwa [← hx2Split] at h
      rw [ptsTo_pair64_split (rb0.x0 + 0x58#64) dqBufMeta fBuf fBufSize, hA58, hUbufSplit]
      prog_enter
      prog_alloca_split (ab 0) into [8, 8, 8, 8]
      prog_steps
      simp only [hBzFalse, Bool.false_eq_true, ↓reduceIte]
      prog_branch_false by exact hx2Ne1
      prog_steps
      let restF := ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1 ∗
        ptsToU32 rb0.x0 .full flagsOld ∗ ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
        ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize ∗
        ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp
      refine wpOps_call_mkV4GprSpec_ret64_erased
        (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
        (argBvs := [SYS_READV, fdW32.signExtend 64, ab 0, 2#64])
        (hArgs := by simp [envGetList, envGet, SYS_READV]) (hLen := rfl) (F := restF) ?_ ?_
      · dsimp only [Val.encodeLE, Val.as64, restF]
        have hJoin := ptsTo_iovec2_join (ab 0) rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize
        refine Entails.trans (Q := (⌜SYS_READV = SYS_READV ∧ fdW32.signExtend 64 = fdW32.signExtend 64 ∧
            ab 0 ≠ 0#64 ∧ 2#64 = 2#64⌝ ∗ ((ptsTo (ab 0) .full (leBytes64 rb0.x1) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 (rb0.x2 - 1#64)) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 fBuf) ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 fBufSize)) ∗
            ptsToUninit rb0.x1 (rb0.x2.toNat - 1) ∗ ptsToUninit fBuf fBufSize.toNat ∗ P rb0)) ∗ restF)
          (Entails.trans (Q := ⌜SYS_READV = SYS_READV ∧ fdW32.signExtend 64 = fdW32.signExtend 64 ∧
              ab 0 ≠ 0#64 ∧ 2#64 = 2#64⌝ ∗ _)
            (pure_sepConj_intro_left ⟨rfl, rfl, hAbNe, rfl⟩ Entails.rfl) (by dsimp only [restF]; sep_perm)) ?_
        rw [hJoin]; exact Entails.rfl
      · intro rv1; dsimp only []; rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hRv1 => ?_; subst hRv1
        rcases hshape rb0 hPhi with ⟨hC0Le, hC1Le, hTotMax, hC1Full⟩
        have hTotLt : totalLen < syscallErrThreshold := ofNat_lt_syscallErrThreshold hTotMax
        refine wpOps_call_mkV4GprSpec_ret64_erased
          (hCall := Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
          (argBvs := [totalLen]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
          (F := ptsTo (ab 0) .full iovBs ∗ ptsTo rb0.x1 .full (c0 rb0) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (c0 rb0).length) ((rb0.x2.toNat - 1) - (c0 rb0).length) ∗
            ptsTo fBuf .full (c1 rb0) ∗
            ptsToUninit (fBuf + BitVec.ofNat 64 (c1 rb0).length) (fBufSize.toNat - (c1 rb0).length) ∗ Q rb0 ∗ restF)
          (pure_sepConj_intro_left hTotLt (by sep_perm)) ?_
        intro rv2; dsimp only [restF, totalLen]
        refine pure_sepConj_elim_left fun hRv2 => ?_; subst hRv2
        rw [← ptsTo_iovec2_join (ab 0) rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize]
        prog_steps
        have hReclLe := reclaim_ab0_iovec2_le (ab 0) rb0.x1 (rb0.x2 - 1#64) fBuf fBufSize
        dsimp only [postBody]
        cases hC0 : c0 rb0 with
        | nil =>
          cases hC1 : c1 rb0 with
          | nil =>
            rw [hC0] at hC0Le hTotMax hC1Full; rw [hC1] at hC1Le hTotMax hC1Full
            prog_branch_true by rfl
            prog_steps
            dsimp only [allocaRes, allocaResAux, stdioRead_l2, matchGprList]
            rw [ptsTo_nil, ptsTo_nil, ptsTo_pair64_split (rb0.x0 + 88#64) dqBufMeta fBuf fBufSize, hA58, hUbufSplit]
            simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, BitVec.add_zero]
            have hFlags : Val.encodeLE .w32 (.int .w32 (flagsOld ||| if (!(0#64 == 0#64)) = true then 32#32 else 16#32)) =
                leBytes32 (flagsOld ||| 0x10#32) := by simp [Val.encodeLE, Val.asInt]
            rw [hFlags]
            refine Entails.trans (Q :=
              (ptsTo (ab 0) .full (leBytes64 rb0.x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (rb0.x2 - 1#64)) ∗
               ptsTo (ab 0 + 16#64) .full (leBytes64 fBuf) ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 fBufSize)) ∗
              ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
               (⌜True⌝ ∗ ptsToU32 rb0.x0 .full (flagsOld ||| 0x10#32) ∗
                ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
                (ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize) ∗
                ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗
                (ptsToUninit rb0.x1 (rb0.x2.toNat - 1) ∗ ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1) ∗
                ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)))
              (Entails.trans (by sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left trivial (by unfold ptsToU32; sep_perm)))))
              (Entails.trans (sepConj_mono_left _ hReclLe) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
          | cons b1 r1 =>
            rw [hC0, hC1] at hC1Full
            have hZero := hC1Full (by simp)
            simp at hZero; omega
        | cons b0 r0 =>
          cases hC1 : c1 rb0 with
          | nil =>
            rw [hC0] at hC0Le hTotMax hC1Full; rw [hC1] at hC1Le hTotMax hC1Full
            have hSleF : (BitVec.ofNat 64 ((b0 :: r0).length + [].length)).sle 0#64 = false :=
              ofNat_pos_sle_zero_false (by simp) hTotMax
            have hX2Sub : rb0.x2 - 1#64 = BitVec.ofNat 64 (rb0.x2.toNat - 1) := by
              have hEq : rb0.x2 = BitVec.ofNat 64 rb0.x2.toNat := by simp
              have hLt : rb0.x2.toNat < 2 ^ 64 := rb0.x2.isLt
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rb0.x2.toNat - 1 < 2 ^ 64)]
              omega
            have hUleT : (BitVec.ofNat 64 ((b0 :: r0).length + ([] : List (BitVec 8)).length)).ule (rb0.x2 - 1#64) = true := by
              rw [hX2Sub]
              exact ofNat_ule_of_le (by simp only [List.length_nil, Nat.add_zero]; exact hC0Le)
                (by change rb0.x2.toNat ≤ 0x7ffff000 at hx2Max; omega)
            prog_branch_false by exact hSleF
            prog_steps
            prog_branch_true by exact hUleT
            prog_steps
            dsimp only [allocaRes, allocaResAux, stdioRead_l2, matchGprList]
            rw [ptsTo_nil, ptsTo_pair64_split (rb0.x0 + 88#64) dqBufMeta fBuf fBufSize, hA58]
            simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, BitVec.add_zero]
            have hTailSplit : ptsToUninit (rb0.x1 + BitVec.ofNat 64 (b0 :: r0).length) (rb0.x2.toNat - (b0 :: r0).length) =
                (ptsToUninit (rb0.x1 + BitVec.ofNat 64 (b0 :: r0).length) ((rb0.x2.toNat - 1) - (b0 :: r0).length) ∗
                 ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1) := by
              have hSum : rb0.x2.toNat - (b0 :: r0).length = ((rb0.x2.toNat - 1) - (b0 :: r0).length) + 1 := by omega
              have hAddr : rb0.x1 + BitVec.ofNat 64 (b0 :: r0).length + BitVec.ofNat 64 ((rb0.x2.toNat - 1) - (b0 :: r0).length) =
                  rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
              have h := ptsToUninit_split (rb0.x1 + BitVec.ofNat 64 (b0 :: r0).length)
                ((rb0.x2.toNat - 1) - (b0 :: r0).length) 1 (by change rb0.x2.toNat ≤ 0x7ffff000 at hx2Max; omega)
              rwa [← hSum, hAddr] at h
            rw [hTailSplit]
            refine Entails.trans (Q :=
              (ptsTo (ab 0) .full (leBytes64 rb0.x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (rb0.x2 - 1#64)) ∗
               ptsTo (ab 0 + 16#64) .full (leBytes64 fBuf) ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 fBufSize)) ∗
              ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
               (⌜True⌝ ∗ ptsToU32 rb0.x0 .full flagsOld ∗
                ptsTo (rb0.x0 + 8#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
                (ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize) ∗
                ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗ ptsTo rb0.x1 .full (b0 :: r0) ∗
                (ptsToUninit (rb0.x1 + BitVec.ofNat 64 (b0 :: r0).length) ((rb0.x2.toNat - 1) - (b0 :: r0).length) ∗
                 ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1) ∗
                ptsToUninit fBuf fBufSize.toNat ∗ Q rb0)))
              (Entails.trans (by sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left trivial (by sep_perm)))))
              (Entails.trans (sepConj_mono_left _ hReclLe) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
          | cons b1 r1 =>
            rw [hC0] at hC0Le hTotMax hC1Full; rw [hC1] at hC1Le hTotMax hC1Full
            have hFull : (b0 :: r0).length = rb0.x2.toNat - 1 := hC1Full (List.cons_ne_nil _ _)
            have hSleF : (BitVec.ofNat 64 ((b0 :: r0).length + (b1 :: r1).length)).sle 0#64 = false :=
              ofNat_pos_sle_zero_false (by simp only [List.length_cons]; omega) hTotMax
            have hX2Sub : rb0.x2 - 1#64 = BitVec.ofNat 64 (rb0.x2.toNat - 1) := by
              have hLt : rb0.x2.toNat < 2 ^ 64 := rb0.x2.isLt
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rb0.x2.toNat - 1 < 2 ^ 64)]
              omega
            have hUleF : (BitVec.ofNat 64 ((b0 :: r0).length + (b1 :: r1).length)).ule (rb0.x2 - 1#64) = false := by
              rw [hX2Sub]
              exact ofNat_gt_ule_false (by simp only [List.length_cons] at hFull ⊢; omega)
                (by change _ ≤ 0x7ffff000 at hTotMax; omega)
            have hA8 : rb0.x0 + 8#64 + 8#64 = rb0.x0 + 16#64 := by bv_omega
            have hDst : rb0.x1 + rb0.x2 + (-1#64) = rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1) := by
              rw [← hX2Sub]; bv_omega
            have hRend : fBuf + (BitVec.ofNat 64 ((b0 :: r0).length + (b1 :: r1).length) - (rb0.x2 - 1#64)) =
                fBuf + BitVec.ofNat 64 (b1 :: r1).length := by
              rw [hX2Sub, ← hFull, BitVec.ofNat_add]; bv_omega
            prog_branch_false by exact hSleF
            prog_steps
            prog_branch_false by exact hUleF
            rw [ptsTo_pair64_split (rb0.x0 + 8#64) .full rposOld rendOld, hA8]
            rw [ptsTo_cons_split fBuf .full b1 r1 (by change _ ≤ 0x7ffff000 at hTotMax; simp at hTotMax; omega)]
            have hUninitEq : ptsToUninit (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) 1 =
                ptsToUninit (rb0.x1 + rb0.x2 + (-1#64)) 1 := by rw [hDst]
            rw [hUninitEq]
            prog_steps
            prog_branch_false by exact hBzFalse
            prog_steps
            dsimp only [allocaRes, allocaResAux, stdioRead_l2, matchGprList]
            rw [ptsTo_pair64_split (rb0.x0 + 88#64) dqBufMeta fBuf fBufSize, hA58]
            rw [ptsTo_pair64_split (rb0.x0 + 8#64) .full (fBuf + 1#64) (fBuf + BitVec.ofNat 64 (b1 :: r1).length), hA8]
            rw [hDst, hRend]
            have hRemZero : (rb0.x2.toNat - 1) - (b0 :: r0).length = 0 := by omega
            rw [hRemZero, ptsToUninit_zero]
            have hApp : ptsTo rb0.x1 .full (b0 :: (r0 ++ [b1])) =
                (ptsTo rb0.x1 .full (b0 :: r0) ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) .full [b1]) := by
              rw [← List.cons_append, ← hFull]
              exact @ptsTo_append rb0.x1 .full (b0 :: r0) [b1]
                (by change _ ≤ 0x7ffff000 at hTotMax; simp only [List.length_cons, List.length_nil] at hTotMax ⊢; omega)
            rw [hApp]
            refine Entails.trans (Q :=
              (ptsTo (ab 0) .full (leBytes64 rb0.x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 (rb0.x2 - 1#64)) ∗
               ptsTo (ab 0 + 16#64) .full (leBytes64 fBuf) ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 fBufSize)) ∗
              ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ emp) ∗
               (⌜rb0.x2 = rb0.x2⌝ ∗ ptsToU32 rb0.x0 .full flagsOld ∗
                (ptsToU64 (rb0.x0 + 8#64) .full (fBuf + 1#64) ∗
                 ptsToU64 (rb0.x0 + 16#64) .full (fBuf + BitVec.ofNat 64 (b1 :: r1).length)) ∗
                (ptsToU64 (rb0.x0 + 88#64) dqBufMeta fBuf ∗ ptsToU64 (rb0.x0 + 96#64) dqBufMeta fBufSize) ∗
                ptsToU32 (rb0.x0 + 120#64) dqFd fdW32 ∗
                (ptsTo rb0.x1 .full (b0 :: r0) ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 (rb0.x2.toNat - 1)) .full [b1]) ∗
                (ptsTo fBuf .full [b1] ∗ ptsTo (fBuf + 1#64) .full r1) ∗
                ptsToUninit (fBuf + BitVec.ofNat 64 (b1 :: r1).length) (fBufSize.toNat - (b1 :: r1).length) ∗ Q rb0)))
              (Entails.trans (by sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left rfl (by unfold ptsToU64; sep_perm)))))
              (Entails.trans (sepConj_mono_left _ hReclLe) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    ) cap hsp hcap

/-- Multi-byte (`2 ≤ len`) interactive `stdin` 2-segment `SYS_readv` theorem for musl `__stdio_read`. -/
theorem stdio_read_readv_stdin_interactive_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFd : Dfrac) (flagsOld : BitVec 32) (rposOld rendOld fBuf fBufSize : BitVec 64) (len : Nat)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64) (hlen2 : 2 ≤ len)
    (htot_max : (len - 1) + fBufSize.toNat ≤ MAX_RW_COUNT)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadv2Step avail queue (len - 1) fBufSize.toNat
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x2 = BitVec.ofNat 64 len ∧ (closed &&& 1#3) = 0#3 ∧
            32 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
           stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          match c0, c1 with
          | [], [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
             stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
             channelTrace (evs ++ (c0 ++ c1).map .stdinByte))
          | b0 :: r0, [] => ⌜rb'.x0 = BitVec.ofNat 64 (b0 :: r0).length⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsTo rb.x1 .full (b0 :: r0) ∗
             ptsToUninit (rb.x1 + BitVec.ofNat 64 (b0 :: r0).length) (len - (b0 :: r0).length) ∗
             ptsToUninit fBuf fBufSize.toNat ∗
             stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
             channelTrace (evs ++ (c0 ++ c1).map .stdinByte))
          | xs0, b1 :: r1 => ⌜rb'.x0 = rb.x2⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b1 :: r1).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsTo rb.x1 .full (xs0 ++ [b1]) ∗
             ptsTo fBuf .full (b1 :: r1) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b1 :: r1).length) (fBufSize.toNat - (b1 :: r1).length) ∗
             stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
             channelTrace (evs ++ (c0 ++ c1).map .stdinByte)) } := by
  intro res c0 c1 avail' queue'
  have hBufPosNat : 0 < fBufSize.toNat :=
    Nat.pos_of_ne_zero fun h => hbufsz_pos (BitVec.eq_of_toNat_eq (by simpa using h))
  have hLenMax : len ≤ MAX_RW_COUNT := by omega
  have hLenToNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by change len ≤ 0x7ffff000 at hLenMax; omega)
  have hSh := interactiveReadv2Step_shape avail queue (len - 1) fBufSize.toNat
  have h := stdio_read_readv_generic_sym_ok (onExit := onExit) (pl := pl) (dqBufMeta := dqBufMeta) (dqFd := dqFd)
    (flagsOld := flagsOld) (fdW32 := 0#32) (rposOld := rposOld) (rendOld := rendOld) (fBuf := fBuf) (fBufSize := fBufSize)
    (Φ := fun rb => rb.x2 = BitVec.ofNat 64 len ∧ (closed &&& 1#3) = 0#3)
    (P := fun _ => stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
    (Q := fun _ => stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
      channelTrace (evs ++ (c0 ++ c1).map .stdinByte))
    (c0 := fun _ => c0) (c1 := fun _ => c1) hpl hbufsz_pos
    (fun rb ⟨hx2, _⟩ => by
      rw [hx2, hLenToNat]
      have h1 : c0.length ≤ len - 1 := hSh.1
      have h2 : c1.length ≤ fBufSize.toNat := hSh.2.1
      exact ⟨h1, h2, by omega, hSh.2.2⟩)
    fun pc rb rSvc hAl ⟨hx2, hOpen⟩ _ hNr hA0 _ hVa hA2 => by
      have hLt : len < 2 ^ 64 := by change len ≤ 0x7ffff000 at hLenMax; omega
      have hSub : rb.x2 - 1#64 = BitVec.ofNat 64 (len - 1) := by
        rw [hx2]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)]
        omega
      have hEnc : encodeIovecLens [(rb.x1, len - 1), (fBuf, fBufSize.toNat)] =
          (leBytes64 rb.x1 ++ leBytes64 (rb.x2 - 1#64)) ++ (leBytes64 fBuf ++ leBytes64 fBufSize) := by
        simp [encodeIovecLens, hSub, BitVec.ofNat_toNat, List.append_assoc]
      have hStep := Reaches.step_sys_readv2_stdin_interactive (onExit := onExit) (pc := pc) (rb := rSvc)
        (dqIov := .full) (b0 := rb.x1) (b1 := fBuf) (l0 := len - 1) (l1 := fBufSize.toNat)
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := closed) (evs := evs) (allBytes := allBytes)
        hAl hNr (by rw [hA0]; decide) hOpen (by rw [hA2]; decide) hVa htot_max (by omega) (by omega)
      dsimp only [] at hStep; rw [hEnc, hx2] at hStep
      dsimp only [c0, c1, avail', queue', res]
      rw [hx2, hLenToNat]
      exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hStep
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  dsimp only [] at h ⊢
  refine Reaches.mono_pre (P' := ⌜rb.x2 = BitVec.ofNat 64 len ∧ (closed &&& 1#3) = 0#3 ∧
      32 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
    (stdioReadCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToU32 rb.x0 .full flagsOld ∗ ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
       ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
       ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
       stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx2, hOpen, _, _⟩ => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) (h rb cap hsp hcap)
  · rw [hx2, hLenToNat]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hlen2, hLenMax, rfl, hOpen⟩ (by sep_perm)))))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hx2, hLenToNat]; cases c0 <;> cases c1 <;> sep_perm

/-- Multi-byte (`2 ≤ len`) `.localFile` 2-segment `SYS_readv` theorem for musl `__stdio_read`. -/
theorem stdio_read_readv_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqBufMeta dqFd dqFs : Dfrac) (flagsOld fdW32 : BitVec 32)
    (rposOld rendOld fBuf fBufSize : BitVec 64) (len : Nat)
    (desc : FdEntry) (tree : FsTree) (inode : FsInode) (content : List (BitVec 8))
    (hpl : StdioReadPlacement pl) (hbufsz_pos : fBufSize ≠ 0#64) (hlen2 : 2 ≤ len)
    (htot_max : (len - 1) + fBufSize.toNat ≤ MAX_RW_COUNT) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    let c0 := (content.drop desc.offset).take (len - 1)
    let c1 := (content.drop (desc.offset + c0.length)).take fBufSize.toNat
    AbiCallOk onExit (pl.symAddr "__stdio_read") (stdioReadCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x2 = BitVec.ofNat 64 len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            tree.inodes desc.ino = some inode ∧ inode.content = .file content ∧
            desc.offset + ((len - 1) + fBufSize.toNat) ≤ MAX_LFS_FILESIZE ∧
            32 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
          (ptsToU32 rb.x0 .full flagsOld ∗
           ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
           ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
           ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
           fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
        post := fun rb rb' =>
          match c0, c1 with
          | [], [] => ⌜rb'.x0 = 0#64⌝ ∗
            (ptsToU32 rb.x0 .full (flagsOld ||| 0x10#32) ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
             fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗ fsTreeOwn dqFs tree)
          | b0 :: r0, [] => ⌜rb'.x0 = BitVec.ofNat 64 (b0 :: r0).length⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb.x1 .full (b0 :: r0) ∗
             ptsToUninit (rb.x1 + BitVec.ofNat 64 (b0 :: r0).length) (len - (b0 :: r0).length) ∗
             ptsToUninit fBuf fBufSize.toNat ∗
             fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗ fsTreeOwn dqFs tree)
          | xs0, b1 :: r1 => ⌜rb'.x0 = rb.x2⌝ ∗
            (ptsToU32 rb.x0 .full flagsOld ∗
             ptsTo (rb.x0 + 0x08#64) .full (leBytes64 (fBuf + 1#64) ++ leBytes64 (fBuf + BitVec.ofNat 64 (b1 :: r1).length)) ∗
             ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
             ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsTo rb.x1 .full (xs0 ++ [b1]) ∗
             ptsTo fBuf .full (b1 :: r1) ∗
             ptsToUninit (fBuf + BitVec.ofNat 64 (b1 :: r1).length) (fBufSize.toNat - (b1 :: r1).length) ∗
             fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗ fsTreeOwn dqFs tree) } := by
  intro fd c0 c1
  have hBufPosNat : 0 < fBufSize.toNat :=
    Nat.pos_of_ne_zero fun h => hbufsz_pos (BitVec.eq_of_toNat_eq (by simpa using h))
  have hLenMax : len ≤ MAX_RW_COUNT := by omega
  have hLenToNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by change len ≤ 0x7ffff000 at hLenMax; omega)
  have hC0Le : c0.length ≤ len - 1 := List.length_take_le _ _
  have hC1Le : c1.length ≤ fBufSize.toNat := List.length_take_le _ _
  have hC1Full : c1 ≠ [] → c0.length = len - 1 := by
    intro hNe
    have hPos : 0 < c1.length := List.length_pos_iff.mpr hNe
    have hC1Len : c1.length = min fBufSize.toNat (content.length - (desc.offset + c0.length)) := by
      simp [c1, List.length_take, List.length_drop]
    have hC0Len : c0.length = min (len - 1) (content.length - desc.offset) := by
      simp [c0, List.length_take, List.length_drop]
    omega
  have h := stdio_read_readv_generic_sym_ok (onExit := onExit) (pl := pl) (dqBufMeta := dqBufMeta) (dqFd := dqFd)
    (flagsOld := flagsOld) (fdW32 := fdW32) (rposOld := rposOld) (rendOld := rendOld) (fBuf := fBuf) (fBufSize := fBufSize)
    (Φ := fun rb => rb.x2 = BitVec.ofNat 64 len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧ desc.accMode.canRead = true ∧ tree.inodes desc.ino = some inode ∧
      inode.content = .file content ∧ desc.offset + ((len - 1) + fBufSize.toNat) ≤ MAX_LFS_FILESIZE)
    (P := fun _ => fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
    (Q := fun _ => fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗ fsTreeOwn dqFs tree)
    (c0 := fun _ => c0) (c1 := fun _ => c1) hpl hbufsz_pos
    (fun rb ⟨hx2, _⟩ => by rw [hx2, hLenToNat]; exact ⟨hC0Le, hC1Le, by omega, hC1Full⟩)
    fun pc rb rSvc hAl ⟨hx2, hFd3, hFdLt, hKind, hRd, hIno, hCont, hLfs⟩ _ hNr hA0 _ hVa hA2 => by
      have hFdTrunc : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hA0]; dsimp only [fd]; bv_solve
      have hLt : len < 2 ^ 64 := by change len ≤ 0x7ffff000 at hLenMax; omega
      have hSub : rb.x2 - 1#64 = BitVec.ofNat 64 (len - 1) := by
        rw [hx2]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by omega : len - 1 < 2 ^ 64)]
        omega
      have hEnc : encodeIovecLens [(rb.x1, len - 1), (fBuf, fBufSize.toNat)] =
          (leBytes64 rb.x1 ++ leBytes64 (rb.x2 - 1#64)) ++ (leBytes64 fBuf ++ leBytes64 fBufSize) := by
        simp [encodeIovecLens, hSub, BitVec.ofNat_toNat, List.append_assoc]
      have hStep := Reaches.step_sys_readv2_file (onExit := onExit) (pc := pc) (rb := rSvc)
        (fd := fd) (dqFs := dqFs) (dqIov := .full) (desc := desc) (tree := tree) (inode := inode) (content := content)
        (b0 := rb.x1) (b1 := fBuf) (l0 := len - 1) (l1 := fBufSize.toNat)
        hAl hNr hFdTrunc hFd3 hFdLt hKind hRd hIno hCont (by rw [hA2]; decide) hVa htot_max hLfs (by omega) (by omega)
      dsimp only [] at hStep; rw [hEnc, hx2] at hStep
      dsimp only [c0, c1]
      rw [hx2, hLenToNat]
      exact Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hStep
  rw [AbiCallOk.def_iff] at h ⊢; intro rb cap hsp hcap
  dsimp only [] at h ⊢
  refine Reaches.mono_pre (P' := ⌜rb.x2 = BitVec.ofNat 64 len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧ desc.accMode.canRead = true ∧ tree.inodes desc.ino = some inode ∧
      inode.content = .file content ∧ desc.offset + ((len - 1) + fBufSize.toNat) ≤ MAX_LFS_FILESIZE ∧
      32 ≤ rb.sp.toNat ∧ rb.sp.toNat ≤ USER_VA_LIMIT⌝ ∗
    (stdioReadCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToU32 rb.x0 .full flagsOld ∗ ptsTo (rb.x0 + 0x08#64) .full (leBytes64 rposOld ++ leBytes64 rendOld) ∗
       ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
       ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗ ptsToUninit rb.x1 len ∗ ptsToUninit fBuf fBufSize.toNat ∗
       fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx2, h1, h2, h3, h4, h5, h6, h7, _, _⟩ => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) (h rb cap hsp hcap)
  · rw [hx2, hLenToNat]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hlen2, hLenMax, rfl, h1, h2, h3, h4, h5, h6, h7⟩ (by sep_perm)))))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hx2, hLenToNat]; cases c0 <;> cases c1 <;> sep_perm

end -- public section

end VerifiedLibraries.MuslRust.StdioHooks
