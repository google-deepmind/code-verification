/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigDefs

import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Musl.Generated.ZigSnprintfTowriteV4
import VerifiedLibraries.Musl.Generated.ZigSnprintfSnWriteV4
import VerifiedLibraries.Musl.Generated.ZigSnprintfFwritexV4
import VerifiedLibraries.Musl.Generated.ZigSnprintfPadV4

/-!
# Verified Leaf Atoms for Zig 0.17.1 / Musl 1.2.5 `snprintf`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigLeaves`)

ProofLib V5 (`MidProg`) machine-code verifications of 4 leaf atoms of Zig 0.17.1 / musl 1.2.5
`snprintf` (`pop_arg` lives in `ZigPopArg.lean`):
- `__towrite` (`zigTowriteAtom`, `18` insns, `0` B stack)
- `sn_write` (`zigSnWriteAtom`, `43` insns, `80` B stack)
- `__fwritex` (`zigFwritexAtom`, `68` insns, `80` B stack)
- `pad` (`zigPadAtom`, `39` insns, `384` B stack)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfTowriteV4
open VerifiedLibraries.Musl.Generated.ZigSnprintfSnWriteV4
open VerifiedLibraries.Musl.Generated.ZigSnprintfFwritexV4
open VerifiedLibraries.Musl.Generated.ZigSnprintfPadV4

/-! ## Shared Private Helpers -/

private theorem veneers_of_none {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {atom : CodeAtom} (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hven)

private def memcpyV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
      ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private theorem fnSpecAt_memcpyV4Spec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {dq : Dfrac} {srcBs : List (BitVec 8)} {sn : Nat}
    (hCc : cc = aapcs64CallConv 3 1 0 0 false)
    (hSig : callConvToCallSig? cc sn .sysv = some sig)
    (hSn : 16 ≤ sn)
    (hOk : AbiCallOk onExit entry ctx (zigMemcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (memcpyV4Spec ccId dq srcBs)) := by
  subst hCc
  exact abiCallOk_seam_fnSpecAt hSig hSn
    (fun rb => by
      dsimp only [memcpyV4Spec, zigMemcpyUninitSpec, readCallConvArgs]
      refine pure_sepConj_elim_left fun h => ?_
      exact pure_sepConj_intro_left h (by rw [h.1]; exact Entails.refl _))
    (fun rb rb' => by dsimp only [memcpyV4Spec, zigMemcpyUninitSpec, readCallConvArgs, readCallConvRets]; exact Entails.refl _)
    hOk

private theorem ptsTo_downgrade_merge_uninit (base : BitVec 64) (bs : List (BitVec 8))
    (tot : Nat) (hle : bs.length ≤ tot) :
    (ptsTo base .full bs ∗ ptsToUninit (base + BitVec.ofNat 64 bs.length) (tot - bs.length)) ⊢
      |==> ptsToUninit base tot := by
  have hDown : ptsTo base .full bs ⊢ |==> ptsToUninit base bs.length :=
    AtomSep.stackFrame_ptsTo_to_uninit_len rfl
  have hStep : (ptsTo base .full bs ∗
      ptsToUninit (base + BitVec.ofNat 64 bs.length) (tot - bs.length)) ⊢
      |==> (ptsToUninit base bs.length ∗
            ptsToUninit (base + BitVec.ofNat 64 bs.length) (tot - bs.length)) :=
    Entails.trans (sepConj_mono hDown (Entails.refl _)) (bupd_frame_r _ _)
  refine Entails.trans hStep (bupd_mono ?_)
  have hm := AtomSep.ptsToUninit_coalesce_entails (addr1 := base)
    (addr2 := base + BitVec.ofNat 64 bs.length) (m := bs.length) (n := tot - bs.length) rfl
  rwa [Nat.add_sub_of_le hle] at hm

private theorem sepConj_elim_r' (P Q : SepProp) : (P ∗ Q) ⊢ Q := by sep_perm

private theorem bv64_add_ofNat_add' (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_sub_ofNat_sub' {m n : Nat} (hle : n ≤ m) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : m - n < 2 ^ 64)]
  omega

private theorem bv64_min_zero_left (x : BitVec 64) :
    (if (0#64).ult x = true then 0#64 else x) = 0#64 := by
  by_cases h : x = 0#64
  · subst h; decide
  · have hlt : (0#64).ult x = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      have hne : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
      omega
    simp [hlt]

private theorem bv64_csel_min {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a
     else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  have hult : BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [hult]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

private theorem bv64_toNat_ofNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_eq_zero_iff_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [bv64_toNat_ofNat_lt hn] at this
    exact h this

private theorem list_take_min_length {α : Type} (n : Nat) (xs : List α) :
    xs.take (min n xs.length) = xs.take n := by
  by_cases h : n ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

private theorem ptsTo_split_take_drop {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hLen : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 (bs.take k).length) dq (bs.drop k)) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rwa [List.take_append_drop] at h

private theorem snWrite_pack_raw_uninit (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (mode : BitVec 32)
    (acc' : List (BitVec 8))
    (hBufNe : fBuf ≠ 0#64) (hBufVa : fBuf.toNat + fBufSize < 2 ^ 64) :
    (ptsToU32 fAddr .full 0#32 ∗
     ptsToU128 (fAddr + 0x08#64) .full 0#128 ∗
     ptsToU64 (fAddr + 0x20#64) .full (fBuf + BitVec.ofNat 64 fBufSize) ∗
     ptsToU64 (fAddr + 0x28#64) .full fBuf ∗
     ptsToU64 (fAddr + 0x38#64) .full fBuf ∗
     ptsToU64 (fAddr + 0x48#64) .full snWriteAddr ∗
     ptsToU64 (fAddr + 0x58#64) .full fBuf ∗
     ptsToU64 (fAddr + 0x60#64) .full (BitVec.ofNat 64 fBufSize) ∗
     ptsToU32 (fAddr + 0x88#64) .full mode ∗
     ptsToU32 (fAddr + 0x90#64) .full 0xffffffff#32 ∗
     ptsToU64 (fAddr + 0x98#64) .full cookieAddr ∗
     ptsToUninit fBuf fBufSize ∗
     SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail acc') ⊢
    SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
      true acc' [] := by
  unfold SnFileRaw
  refine Entails.trans ?_ (sepExists_intro _ mode)
  refine pure_sepConj_intro_left ⟨hBufNe, hBufVa, Nat.zero_le _, fun h => by cases h⟩ ?_
  simp only [↓reduceIte, List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  sep_perm

/-! ## 1. `__towrite` (`zigTowriteAtom`, `0` B stack) -/

public section

/-- ProofLib V5 verification of Zig/musl `__towrite(f)` on flushed `SnFileRaw` (`buffered = []`),
    uniformly covering both `towriteDone = false` (`false → true`) and `towriteDone = true`. -/
theorem zig_towrite_raw_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigTowriteAtom pl)
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigTowriteAtom.id) ctx
      (zigTowriteRawSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf
        fBufSize bufCap tail towriteDone acc) := by
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      match args with
      | [.int .w64 f] =>
        ⌜f = fAddr⌝ ∗
        SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
          towriteDone acc []
      | _ => ⌜False⌝
    post := fun _ rets =>
      match rets with
      | [.int .w64 r0] =>
        ⌜r0.truncate 32 = 0#32⌝ ∗
        SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
          true acc []
      | _ => ⌜False⌝
  }
  have hLower := zigTowrite_lowerSound onExit pl ctx
    (Arm64EnvCtx.empty (fun _ => 0#64) zigTowrite_ccTable)
    hCode
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame!)
  have hOk : AbiCallOk onExit (pl.atomAddr zigTowriteAtom.id) ctx
      (V4CallSpec.toAbiSpec zigTowrite_cc
        (zigTowrite_hints.frameSize + zigTowrite_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    match args with
    | [.int .w64 f] =>
      dsimp only [v4Spec, SnFileRaw]
      ipm enter as [[pure hf, ⟨mode, [pure hInv, hFlags, hRposRend, hWend, hWpos, hWbase,
        hWrite, hBuf, hBufSz, hMode, hLbf, hCookie, hBufInit, hBufUninit, hCookieOwn]⟩], hAlloca]
      subst hf
      ipm exit
      prog_enter
      prog_steps
      have hBufNil : ([] : List (BitVec 8)).length = 0 := rfl
      have hWposEq : fBuf + BitVec.ofNat 64 ([] : List (BitVec 8)).length = fBuf := by
        rw [hBufNil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [Val.encodeLE, Val.as64, ptsToU128, ptsToU64, ptsToU32, SnFileRaw]
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepExists_intro _ (mode - 1#32 ||| mode))))
      rw [hWposEq]
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
        (pure_sepConj_intro_left rfl
          (pure_sepConj_intro_left ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun h => by cases h⟩
            (Entails.refl _))))
      sep_perm
    | [] | _ :: _ :: _ | .v128 _ :: _ | .bool _ :: _
    | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ =>
      simp only [v4Spec]
      exact pure_sepConj_elim_left False.elim
  refine AbiCallOk.conseq (Nat.le_refl 0)
    (fun rb => by dsimp only [zigTowriteRawSpec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigTowriteRawSpec, V4CallSpec.toAbiSpec, v4Spec, readCallConvRets]; exact Entails.refl _)
    hOk

/-- ProofLib V5 verification of Zig/musl `__towrite(f)` on `SnFileOwn` (transitions `false → true`,
    or preserves `true` when `fBufSize = 0`, returning `w0 = 0`). -/
theorem zig_towrite_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigTowriteAtom pl)
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigTowriteAtom.id) ctx
      (zigTowriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf
        fBufSize bufCap tail towriteDone acc) := by
  have hRaw := zig_towrite_raw_ok onExit pl ctx hCode
    fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail towriteDone acc
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => ?_) (fun rb rb' => ?_) hRaw
  · dsimp only [zigTowriteSpec, zigTowriteRawSpec, SnFileOwn, SnFileRaw]
    ipm enter as [pure hPre, ⟨flushed, ⟨buffered, [pure hApp, ⟨mode, [pure hInv, hRest]⟩]⟩⟩]
    have hBufNil : buffered = [] := by
      rcases hPre.2 with hF | hZ
      · exact hInv.2.2.2 hF
      · have hle : buffered.length ≤ 0 := hZ ▸ hInv.2.2.1
        exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst hBufNil
    simp only [List.append_nil] at hApp
    subst hApp
    ipm goal split; · exact hPre.1
    ipm goal exists mode
    ipm goal split; · exact hInv
    ipm frame!
  · dsimp only [zigTowriteSpec, zigTowriteRawSpec]
    exact sepConj_mono (Entails.refl _) (snFileRaw_to_own (List.append_nil acc))

/-! ## 2. `sn_write` (`zigSnWriteAtom`, `80` B stack) -/

/-- ProofLib V5 (`MidProg`) verification of Zig/musl `sn_write(f, src, len)` flushing both `f->buf`
    and `srcBytes` into `SnCookieOwn` and returning `len`. -/
theorem zig_sn_write_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigSnWriteAtom pl)
    (hVen : ∀ off, pl.veneerAt zigSnWriteAtom.id off = none)
    (hMemcpy : ∀ (dq' : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq' bs))
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (dq : Dfrac)
    (acc srcBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigSnWriteAtom.id) ctx
      (zigSnWriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr
        fBufSize bufCap tail dq acc srcBytes) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "memcpy"
    | 1 => pl.atomAddr zigSnWriteAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 16
    | 1 => 80
    | _ => 0
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr zigSnWrite_ccTable).withCallFam 0 1
      (fun (p : Dfrac × List (BitVec 8)) => memcpyV4Spec 1 p.1 p.2)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam (arm64ExtSound_empty symAddr zigSnWrite_ccTable stackOf)
      (by rfl) (by rfl)
      (fun p => fnSpecAt_memcpyV4Spec rfl (by rfl) (Nat.le_refl 16) (hMemcpy p.1 p.2))
  let prog : MidProg :=
    MidProg.add MidProg.empty 1
      { fn := zigSnWrite_l2, cc := 0,
        abPred := FrameChunksAbLayout zigSnWrite_hints.frameSize zigSnWrite_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl (fun envCtx _ _ hConvs hEnvCalls =>
      zigSnWrite_lowerSoundWith onExit pl ctx envCtx 16 (fun _ => 16)
        hCode (veneers_of_none hVen) (fun _ _ => Nat.le_refl 16)
        (fun desc calleeCc sig spec hMem hCc hSig hCall => by
          have hDesc : desc ∈ zigSnWrite_hints.callees := hMem
          simp only [zigSnWrite_hints, List.mem_cons, List.not_mem_nil, or_false] at hDesc
          subst hDesc
          refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget_sym_zero]
          exact hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall))
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [f, s, l] =>
      ⌜f = fAddr ∧ s = srcAddr ∧ l = BitVec.ofNat 64 srcBytes.length ∧
        srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo srcAddr dq srcBytes ∗
      SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail true acc
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] =>
      ⌜r0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
      ptsTo srcAddr dq srcBytes ∗
      SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        true (acc ++ srcBytes) []
    | _ => ⌜False⌝
  have hSym1 : pl.atomAddr zigSnWriteAtom.id = ext.symAddr 1 := rfl
  rw [hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl 80) preFn postFn
    (fun rb => by dsimp only [zigSnWriteSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigSnWriteSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [f, s, l] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_elim_r' _ _) ?_
        by_cases hCap0 : bufCap = 0
        · subst hCap0
          dsimp only [SnFileOwn, SnFileRaw, SnCookieOwn]
          simp only [↓reduceIte]
          ipm enter as [pure hPre, hSrc, ⟨flushed, ⟨buffered, [pure hApp,
            ⟨mode, [pure hInv, hFlags, hRposRend, hWend, hWpos, hWbase, hWrite, hBuf, hBufSz,
              hMode, hLbf, hCookie, hBufInit, hBufUninit, [pure hTail0, hCs, hCn, hDummy]]⟩]⟩⟩]
          rcases hPre with ⟨rfl, rfl, rfl, hSrcLt, hSrcVa⟩
          subst hApp
          ipm update hBufAll consuming [hBufInit, hBufUninit] by
            ptsTo_downgrade_merge_uninit fBuf buffered fBufSize hInv.2.2.1
          ipm exit
          prog_inline
          intro ab _
          prog_steps
          simp only [bv64_min_zero_left, beq_self_eq_true, ↓reduceIte]
          prog_steps
          simp only [bv64_min_zero_left, beq_self_eq_true, ↓reduceIte]
          prog_steps
          dsimp only [postFn, Val.encodeLE, Val.as64, Val.asInt, ptsToU64, matchGprList]
          simp only [↓reduceDIte]
          have hPack := snWrite_pack_raw_uninit f snWriteAddr cookieAddr outBuf dummyAddr fBuf
            fBufSize 0 tail mode (flushed ++ buffered ++ srcBytes) hInv.1 hInv.2.1
          have hCook' : (ptsTo cookieAddr .full (leBytes64 dummyAddr) ∗
              ptsTo (cookieAddr + 8#64) .full (leBytes64 0#64) ∗
              ptsTo dummyAddr .full [0#8]) ⊢
              SnCookieOwn cookieAddr outBuf dummyAddr 0 tail (flushed ++ buffered ++ srcBytes) := by
            unfold SnCookieOwn; simp only [↓reduceIte]
            exact pure_sepConj_intro_left hTail0 (Entails.refl _)
          refine Entails.trans ?_ (pure_sepConj_intro_left trivial (sepConj_mono (Entails.refl _) hPack))
          refine Entails.trans (by sep_perm)
            (sepConj_mono (Entails.refl _)
              (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hCook')))))))))))))
        · dsimp only [SnFileOwn, SnFileRaw, SnCookieOwn]
          simp only [hCap0, ↓reduceIte]
          ipm enter as [pure hPre, hSrc, ⟨flushed, ⟨buffered, [pure hApp,
            ⟨mode, [pure hInv, hFlags, hRposRend, hWend, hWpos, hWbase, hWrite, hBuf, hBufSz,
              hMode, hLbf, hCookie, hBufInit, hBufUninit,
              [pure hCapInv, hCs, hCn, hOutWritten, hOutNul, hOutTail]]⟩]⟩⟩]
          rcases hPre with ⟨rfl, rfl, rfl, hSrcLt, hSrcVa⟩
          subst hApp
          have hCapLt : bufCap < 2 ^ 64 := hCapInv.1
          have hOutVa : outBuf.toNat + bufCap ≤ 2 ^ 64 := hCapInv.2
          let cap := bufCap - 1
          let written0 := flushed.take cap
          let w0 := written0.length
          let rem0 := cap - w0
          let written1 := (flushed ++ buffered).take cap
          let w1 := written1.length
          let rem1 := cap - w1
          let written2 := (flushed ++ buffered ++ srcBytes).take cap
          let w2 := written2.length
          let rem2 := cap - w2
          have hW0Le : w0 ≤ cap := by simp only [w0, written0, List.length_take]; exact Nat.min_le_left _ _
          have hW1Le : w1 ≤ cap := by simp only [w1, written1, List.length_take]; exact Nat.min_le_left _ _
          have hW2Le : w2 ≤ cap := by simp only [w2, written2, List.length_take]; exact Nat.min_le_left _ _
          have hRem0Lt : rem0 < 2 ^ 64 := by omega
          have hRem1Lt : rem1 < 2 ^ 64 := by omega
          have hBufLt : buffered.length < 2 ^ 64 := by omega
          have hSubBuf : fBuf + BitVec.ofNat 64 buffered.length - fBuf =
              BitVec.ofNat 64 buffered.length := by bv_omega
          ipm exit
          prog_inline
          intro ab _
          let fnPost : List Val → SepProp := fun rets =>
            matchGprList 1 rets (postFn [f, s, BitVec.ofNat 64 srcBytes.length])
          have hDownBuf := ptsTo_downgrade_merge_uninit fBuf buffered fBufSize hInv.2.2.1
          have hPackPost :
              (ptsTo s dq srcBytes ∗ ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
               ptsToU64 (f + 32#64) .full (fBuf + BitVec.ofNat 64 fBufSize) ∗
               ptsToU64 (f + 40#64) .full fBuf ∗
               ptsToU64 (f + 56#64) .full fBuf ∗ ptsToU64 (f + 72#64) .full snWriteAddr ∗
               ptsToU64 (f + 88#64) .full fBuf ∗ ptsToU64 (f + 96#64) .full (BitVec.ofNat 64 fBufSize) ∗
               ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (f + 152#64) .full cookieAddr ∗
               ptsToUninit fBuf fBufSize ∗
               ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 w2) ∗
               ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 rem2) ∗
               ptsTo outBuf .full written2 ∗
               ptsTo (outBuf + BitVec.ofNat 64 w2) .full [0#8] ∗
               SnTailOwn outBuf bufCap w2 tail) ⊢
              fnPost [Val.int .w64 (BitVec.ofNat 64 srcBytes.length)] := by
            dsimp only [fnPost, postFn, Val.as64, Val.asInt, ptsToU64, matchGprList]
            have hPack := snWrite_pack_raw_uninit f snWriteAddr cookieAddr outBuf dummyAddr fBuf
              fBufSize bufCap tail mode (flushed ++ buffered ++ srcBytes) hInv.1 hInv.2.1
            have hCook : (ptsTo cookieAddr .full (leBytes64 (outBuf + BitVec.ofNat 64 w2)) ∗
                ptsTo (cookieAddr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rem2)) ∗
                ptsTo outBuf .full written2 ∗
                ptsTo (outBuf + BitVec.ofNat 64 w2) .full [0#8] ∗
                SnTailOwn outBuf bufCap w2 tail) ⊢
                SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail (flushed ++ buffered ++ srcBytes) := by
              unfold SnCookieOwn; simp only [hCap0, ↓reduceIte]
              exact pure_sepConj_intro_left hCapInv (Entails.refl _)
            refine Entails.trans ?_ (pure_sepConj_intro_left rfl (sepConj_mono (Entails.refl _) hPack))
            refine Entails.trans (by sep_perm)
              (sepConj_mono (Entails.refl _)
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hCook)))))))))))))
          have hStep2Body :
              (ptsTo s dq srcBytes ∗ ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
               ptsToU64 (f + 32#64) .full (fBuf + BitVec.ofNat 64 fBufSize) ∗
               ptsToU64 (f + 40#64) .full (fBuf + BitVec.ofNat 64 buffered.length) ∗
               ptsToU64 (f + 56#64) .full fBuf ∗ ptsToU64 (f + 72#64) .full snWriteAddr ∗
               ptsToU64 (f + 88#64) .full fBuf ∗ ptsToU64 (f + 96#64) .full (BitVec.ofNat 64 fBufSize) ∗
               ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (f + 152#64) .full cookieAddr ∗
               ptsTo fBuf .full buffered ∗
               ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) ∗
               ptsToU64 cookieAddr .full (outBuf + BitVec.ofNat 64 w1) ∗
               ptsToU64 (cookieAddr + 8#64) .full (BitVec.ofNat 64 rem1) ∗
               ptsTo outBuf .full written1 ∗
               (|==> ptsToUninit (outBuf + BitVec.ofNat 64 w1) 1) ∗
               SnTailOwn outBuf bufCap w1 tail) ⊢
              (if ((if (BitVec.ofNat 64 rem1).ult (BitVec.ofNat 64 srcBytes.length) = true then
                      BitVec.ofNat 64 rem1 else BitVec.ofNat 64 srcBytes.length) == 0#64) = true then
                wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased ext { tlsBase := 0#64 } zigSnWrite_l2 ab fnPost fnPost (fun o _ => onExit o) 4
                  [Val.int .w64 (outBuf + BitVec.ofNat 64 w1), Val.int .w64 (BitVec.ofNat 64 srcBytes.length),
                   Val.int .w64 f]
              else
                wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased ext { tlsBase := 0#64 } zigSnWrite_l2 ab fnPost fnPost (fun o _ => onExit o) 3
                  [Val.int .w64 (outBuf + BitVec.ofNat 64 w1), Val.int .w64 (BitVec.ofNat 64 srcBytes.length),
                   Val.int .w64 f, Val.int .w64 s, Val.int .w64 cookieAddr,
                   Val.int .w64 (if (BitVec.ofNat 64 rem1).ult (BitVec.ofNat 64 srcBytes.length) = true then
                     BitVec.ofNat 64 rem1 else BitVec.ofNat 64 srcBytes.length)]) := by
            rw [bv64_csel_min hRem1Lt hSrcLt, bv64_eq_zero_iff_lt (by omega)]
            let k2 := min rem1 srcBytes.length
            have hW2App : written1 ++ srcBytes.take k2 = written2 := by
              dsimp only [written1, written2, k2, rem1, w1]
              rw [list_take_min_length]
              exact snCookie_take_append cap (flushed ++ buffered) srcBytes
            have hK2Len : (srcBytes.take k2).length = k2 := by rw [List.length_take]; omega
            have hW2LenEq : w1 + k2 = w2 := by
              have h := congrArg List.length hW2App
              simp only [List.length_append, hK2Len] at h
              exact h
            have hRem2Eq : rem1 - k2 = rem2 := by omega
            by_cases hk2 : k2 = 0
            · have hk2' : min rem1 srcBytes.length = 0 := hk2
              simp only [hk2', decide_true, ↓reduceIte]
              have hEqW : w1 = w2 := by omega
              have hEqRem : rem1 = rem2 := by omega
              have hEqBs : written1 = written2 := by
                rw [← hW2App, hk2, List.take_zero, List.append_nil]
              rw [hEqW, hEqRem, hEqBs]
              prog_enter
              have hBoth0 := bupd_pair hDownBuf
                (Entails.refl (|==> ptsToUninit (outBuf + BitVec.ofNat 64 w2) 1))
              refine Entails.trans
                (Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono hBoth0 (Entails.refl _)) (bupd_frame_r _ _)))
                (Entails.trans (bupd_mono ?_)
                  (ProofLib.Core.V5.instElimBupdWpOpsStore (A := progArch arm64V4Arch .erased prog ext
                    { tlsBase := 0#64 } (fun o _ => onExit o)) ..).elim_bupd)
              prog_steps
              dsimp only [Val.encodeLE, ptsToU64]
              exact Entails.trans (by sep_perm) hPackPost
            · have hk2' : min rem1 srcBytes.length ≠ 0 := hk2
              simp only [hk2', decide_false, Bool.false_eq_true, ↓reduceIte]
              prog_enter
              prog_steps
              have hPrep2 := snCookie_prepare_copy_uninit (outBuf := outBuf) (bufCap := bufCap)
                (writtenLen := w1) (k := k2) (tail := tail) (by omega) (by omega) hOutVa
              have hPrep2' : ((|==> ptsToUninit (outBuf + BitVec.ofNat 64 w1) 1) ∗
                  SnTailOwn outBuf bufCap w1 tail) ⊢
                  |==> (ptsToUninit (outBuf + BitVec.ofNat 64 w1) k2 ∗
                        ptsToUninit (outBuf + BitVec.ofNat 64 (w1 + k2)) 1 ∗
                        SnTailOwn outBuf bufCap (w1 + k2) tail) :=
                AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) hPrep2
              have hBoth2 := bupd_pair hPrep2' hDownBuf
              have hSrcSplit : ptsTo s dq srcBytes =
                  (ptsTo s dq (srcBytes.take k2) ∗
                   ptsTo (s + BitVec.ofNat 64 k2) dq (srcBytes.drop k2)) := by
                have h := ptsTo_split_take_drop (addr := s) (dq := dq) (bs := srcBytes) (k := k2) (by omega)
                rwa [hK2Len] at h
              have hCall2 : ext.calls 0 1 (memcpyV4Spec 1 dq (srcBytes.take k2)) :=
                Arm64EnvCtx.withCallFam_self _ 0 1 _ (dq, srcBytes.take k2)
              rw [hSrcSplit]
              refine Entails.trans
                (Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono hBoth2 (Entails.refl _)) (bupd_frame_r _ _)))
                (Entails.trans (bupd_mono ?_)
                  (ProofLib.Core.V5.instElimBupdWpOpsProgCall (A := arm64V4Arch)
                    (P := prog) (ext := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                    (onExit := fun o _ => onExit o) ..).elim_bupd)
              have hUninit2 : ptsToUninit (outBuf + BitVec.ofNat 64 w1) k2 =
                  ptsToUninit (outBuf + BitVec.ofNat 64 w1) (srcBytes.take k2).length :=
                congrArg _ hK2Len.symm
              rw [hUninit2]
              prog_ext_call! hCall2 => r2
              · exact ⟨by rw [hK2Len, bv64_toNat_ofNat_lt (by omega)],
                  by rw [bv64_toNat_ofNat_lt (by omega)]
                     have : (outBuf + BitVec.ofNat 64 w1).toNat = outBuf.toNat + w1 := by
                       rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by omega)]
                       exact Nat.mod_eq_of_lt (by omega)
                     omega,
                  by rw [bv64_toNat_ofNat_lt (by omega)]; omega⟩
              · prog_steps
                rw [bv64_add_ofNat_add', bv64_sub_ofNat_sub' (by omega) hRem1Lt, hW2LenEq, hRem2Eq]
                have hJoinOut : (ptsTo outBuf .full written1 ∗
                    ptsTo (outBuf + BitVec.ofNat 64 w1) .full (srcBytes.take k2)) ⊢
                    ptsTo outBuf .full written2 := by
                  rw [← hW2App, ptsTo_append (by rw [hK2Len]; omega)]
                  exact Entails.refl _
                have hJoinSrc : (ptsTo s dq (srcBytes.take k2) ∗
                    ptsTo (s + BitVec.ofNat 64 k2) dq (srcBytes.drop k2)) ⊢
                    ptsTo s dq srcBytes := by
                  rw [hSrcSplit]; exact Entails.refl _
                dsimp only [Val.encodeLE, ptsToU64]
                refine Entails.trans ?_ hPackPost
                refine Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono hJoinSrc (sepConj_mono hJoinOut (Entails.refl _)))
                    (by sep_perm))
          prog_steps
          rw [hSubBuf, bv64_csel_min hRem0Lt hBufLt, bv64_eq_zero_iff_lt (by omega)]
          let k1 := min rem0 buffered.length
          have hW1App : written0 ++ buffered.take k1 = written1 := by
            dsimp only [written0, written1, k1, rem0, w0]
            rw [list_take_min_length]
            exact snCookie_take_append cap flushed buffered
          have hK1Len : (buffered.take k1).length = k1 := by rw [List.length_take]; omega
          have hW1LenEq : w0 + k1 = w1 := by
            have h := congrArg List.length hW1App
            simp only [List.length_append, hK1Len] at h
            exact h
          have hRem1Eq : rem0 - k1 = rem1 := by omega
          by_cases hk1 : k1 = 0
          · have hk1' : min rem0 buffered.length = 0 := hk1
            simp only [hk1', decide_true, ↓reduceIte]
            have hEqW : w0 = w1 := by omega
            have hEqRem : rem0 = rem1 := by omega
            have hEqBs : written0 = written1 := by
              rw [← hW1App, hk1, List.take_zero, List.append_nil]
            have hDownNul : ptsTo (outBuf + BitVec.ofNat 64 w0) .full [0#8] ⊢
                |==> ptsToUninit (outBuf + BitVec.ofNat 64 w0) 1 :=
              AtomSep.stackFrame_ptsTo_to_uninit_len rfl
            prog_enter
            prog_steps
            rw [← hEqW, ← hEqRem, ← hEqBs] at hStep2Body
            refine Entails.trans ?_ hStep2Body
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono hDownNul (Entails.refl _)) (by sep_perm))
          · have hk1' : min rem0 buffered.length ≠ 0 := hk1
            simp only [hk1', decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_enter
            prog_steps
            have hPrep1 := snCookie_prepare_copy (outBuf := outBuf) (bufCap := bufCap)
              (writtenLen := w0) (k := k1) (tail := tail) (by omega) (by omega) hOutVa
            have hBufSplit : ptsTo fBuf .full buffered =
                (ptsTo fBuf .full (buffered.take k1) ∗
                 ptsTo (fBuf + BitVec.ofNat 64 k1) .full (buffered.drop k1)) := by
              have h := ptsTo_split_take_drop (addr := fBuf) (dq := .full) (bs := buffered) (k := k1) (by omega)
              rwa [hK1Len] at h
            have hCall1 : ext.calls 0 1 (memcpyV4Spec 1 .full (buffered.take k1)) :=
              Arm64EnvCtx.withCallFam_self _ 0 1 _ (Dfrac.full, buffered.take k1)
            rw [hBufSplit]
            refine Entails.trans
              (Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono hPrep1 (Entails.refl _)) (bupd_frame_r _ _)))
              (Entails.trans (bupd_mono ?_)
                (ProofLib.Core.V5.instElimBupdWpOpsProgCall (A := arm64V4Arch)
                  (P := prog) (ext := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) ..).elim_bupd)
            have hUninit1 : ptsToUninit (outBuf + BitVec.ofNat 64 w0) k1 =
                ptsToUninit (outBuf + BitVec.ofNat 64 w0) (buffered.take k1).length :=
              congrArg _ hK1Len.symm
            rw [hUninit1]
            prog_ext_call! hCall1 => r1
            · exact ⟨by rw [hK1Len, bv64_toNat_ofNat_lt (by omega)],
                by rw [bv64_toNat_ofNat_lt (by omega)]
                   have hW0Def : (List.take (bufCap - 1) flushed).length = w0 := rfl
                   rw [hW0Def]
                   have hAdd : (outBuf + BitVec.ofNat 64 w0).toNat = outBuf.toNat + w0 := by
                     rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by omega)]
                     exact Nat.mod_eq_of_lt (by omega)
                   omega,
                by rw [bv64_toNat_ofNat_lt (by omega)]
                   have := hInv.2.1; have := hInv.2.2.1; omega⟩
            · prog_steps
              rw [bv64_add_ofNat_add', bv64_sub_ofNat_sub' (by omega) hRem0Lt, hW1LenEq, hRem1Eq]
              have hJoinOut : (ptsTo outBuf .full written0 ∗
                  ptsTo (outBuf + BitVec.ofNat 64 w0) .full (buffered.take k1)) ⊢
                  ptsTo outBuf .full written1 := by
                rw [← hW1App, ptsTo_append (by rw [hK1Len]; omega)]
                exact Entails.refl _
              have hJoinBuf : (ptsTo fBuf .full (buffered.take k1) ∗
                  ptsTo (fBuf + BitVec.ofNat 64 k1) .full (buffered.drop k1)) ⊢
                  ptsTo fBuf .full buffered := by
                rw [hBufSplit]; exact Entails.refl _
              refine Entails.trans ?_ hStep2Body
              refine Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono hJoinBuf
                  (sepConj_mono hJoinOut
                    (sepConj_mono (bupd_intro (ptsToUninit (outBuf + BitVec.ofNat 64 w1) 1))
                      (Entails.refl _))))
                  (by sep_perm))
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-! ## 3. `__fwritex` (`zigFwritexAtom`, `68` insns, `80` B stack) -/

private theorem bv64_add_ne_zero_of_ne_zero {a : BitVec 64} {n : Nat}
    (hne : a ≠ 0#64) (hNoWrap : a.toNat + n < 2 ^ 64) :
    a + BitVec.ofNat 64 n ≠ 0#64 := by
  intro hEq
  have h1 : (a + BitVec.ofNat 64 n).toNat = 0 := by rw [hEq]; rfl
  rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hNoWrap] at h1
  have ha0 : a.toNat = 0 := by omega
  exact hne (BitVec.eq_of_toNat_eq ha0)

private theorem bv64_sub_add_ofNat (base : BitVec 64) {a b : Nat}
    (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) - (base + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have h1 : (base + BitVec.ofNat 64 a) - (base + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 a - BitVec.ofNat 64 b := by bv_omega
  rw [h1]
  exact bv64_sub_ofNat_sub' hle ha

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `__fwritex(src, len, f)`:
    initializes `f` via `__towrite` when `towriteDone = false`, then either buffers `srcBytes` in
    `f->buf` via `memcpy` or tail-calls `f->write` (`sn_write`) via `br x3`, returning `len`. -/
public theorem zig_fwritex_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigFwritexAtom pl)
    (hVen : ∀ off, pl.veneerAt zigFwritexAtom.id off = none)
    (hTowrite : ∀ (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
      (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (acc : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
          false acc))
    (hMemcpy : ∀ (dq' : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq' bs))
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (dq : Dfrac)
    (towriteDone : Bool) (acc srcBytes : List (BitVec 8))
    (hSnWrite : AbiCallOk onExit snWriteAddr ctx
      (zigSnWriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr
        fBufSize bufCap tail dq acc srcBytes)) :
    AbiCallOk onExit (pl.atomAddr zigFwritexAtom.id) ctx
      (zigFwritexSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr
        fBufSize bufCap tail dq towriteDone acc srcBytes) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__towrite"
    | 1 => pl.symAddr "memcpy"
    | 2 => pl.atomAddr zigFwritexAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 16
    | 2 => 80
    | _ => 0
  let towriteV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 1
      (fun xs => match xs with
        | [f] => ⌜f = fAddr⌝ ∗
            SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
              false acc
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] => ⌜r0.truncate 32 = 0#32⌝ ∗
            SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
              true acc
        | _ => ⌜False⌝)
  let snWriteV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 1
      (fun xs => match xs with
        | [f, s, l] =>
            ⌜f = fAddr ∧ s = srcAddr ∧ l = BitVec.ofNat 64 srcBytes.length ∧
              srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
            ptsTo srcAddr dq srcBytes ∗
            SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
              true acc
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
            ⌜r0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
            ptsTo srcAddr dq srcBytes ∗
            SnFileRaw fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
              true (acc ++ srcBytes) []
        | _ => ⌜False⌝)
  let ext0 := Arm64EnvCtx.empty symAddr zigFwritex_ccTable
  let ext1 := ext0.withCall 0 1 towriteV4Spec
  let ext2 := ext1.withCall 1 3 (memcpyV4Spec 3 dq srcBytes)
  let ext : Arm64EnvCtx := ext2.withCallInd snWriteAddr 0 snWriteV4Spec
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf :=
    arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 1) (nRets := 1)
      (arm64ExtSound_empty symAddr zigFwritex_ccTable stackOf)
      (by rfl) (Nat.le_refl 0)
      (fun rb => by
        dsimp only [zigTowriteSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun h => ?_
        exact pure_sepConj_intro_left ⟨h, Or.inl rfl⟩ (Entails.refl _))
      (fun rb rb' => by dsimp only [zigTowriteSpec, aapcs64GprVals]; exact Entails.refl _)
      (hTowrite fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail acc)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf :=
    arm64ExtSound_withCall hExt1 (by rfl) (by rfl)
      (fnSpecAt_memcpyV4Spec (ccId := 3) (sn := 16) rfl (by rfl) (Nat.le_refl 16) (hMemcpy dq srcBytes))
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf := hExt2
  have hSnWriteFn : ctx ⊢ FnSpecAt onExit snWriteAddr
      (V4CallSpec.toCallSpec (CallSig.c 3 1 80 .sysv) snWriteV4Spec) :=
    fnSpecAt_of_abiCallOk_gpr (ccId := 0) (nArgs := 3) (nRets := 1) (stackNeed := 80)
      (Nat.le_refl 80)
      (fun rb => by dsimp only [zigSnWriteSpec, aapcs64GprVals]; exact Entails.refl _)
      (fun rb rb' => by dsimp only [zigSnWriteSpec, aapcs64GprVals]; exact Entails.refl _)
      hSnWrite
  let prog : MidProg := MidProg.empty.add 2
    { fn := zigFwritex_l2, cc := 0,
      abPred := FrameChunksAbLayout zigFwritex_hints.frameSize zigFwritex_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    (arm64ProgLinked_empty hExtSound).add (by rfl) (fun envCtx hSym hInd hConv hEnv => by
      have hLs := zigFwritex_lowerSoundWith onExit pl ctx envCtx 16
        (fun d => stackOf d.sym) hCode (veneers_of_none hVen)
        (by intro d hd; simp only [zigFwritex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> simp [stackOf])
        (by
          intro desc calleeCc sig spec hMem hLk hSig hCall
          simp only [zigFwritex_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnv 0 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnv 1 3 calleeCc sig spec hLk hSig hCall)
        (by
          intro desc calleeCc targetPc spec hMem hLk hCallInd
          rw [hInd] at hCallInd
          rcases hCallInd with ⟨rfl, hCcId, rfl⟩ | hFalse
          · simp only [zigFwritex_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · refine ⟨80, CallSig.c 3 1 80 .sysv, by decide, ?_, hSnWriteFn⟩
              dsimp only [zigFwritex_ccTable, zigFwritex_ccEntries] at hLk
              cases hLk
              rfl
            · cases hCcId
          · exact False.elim hFalse)
      exact hLs)
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [s, l, f] =>
      ⌜s = srcAddr ∧ l = BitVec.ofNat 64 srcBytes.length ∧ f = fAddr ∧
        srcBytes.length < 2 ^ 64 ∧ srcAddr.toNat + srcBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo srcAddr dq srcBytes ∗
      SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        towriteDone acc
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [r0] =>
      ⌜r0 = BitVec.ofNat 64 srcBytes.length⌝ ∗
      ptsTo srcAddr dq srcBytes ∗
      SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        true (acc ++ srcBytes)
    | _ => ⌜False⌝
  have hSym2 : pl.atomAddr zigFwritexAtom.id = ext.symAddr 2 := rfl
  rw [hSym2]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl 80) preFn postFn
    (fun rb => by dsimp only [zigFwritexSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigFwritexSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [s, l, f] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_elim_r' _ _) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, rfl, rfl, hSrcLt, hSrcVa⟩
        prog_inline
        intro ab _
        let fnPost : List Val → SepProp := fun rets =>
          matchGprList 1 rets (postFn [s, BitVec.ofNat 64 srcBytes.length, f])
        have hPostTowrite :
            ∀ (flushed buffered : List (BitVec 8)) (mode : BitVec 32),
              flushed ++ buffered = acc →
              (fBuf ≠ 0#64 ∧ fBuf.toNat + fBufSize < 2 ^ 64 ∧ buffered.length ≤ fBufSize ∧
                (true = false → buffered = [])) →
              (ptsTo s dq srcBytes ∗ ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
               ptsToU64 (f + 32#64) .full (fBuf + BitVec.ofNat 64 fBufSize) ∗
               ptsToU64 (f + 40#64) .full (fBuf + BitVec.ofNat 64 buffered.length) ∗
               ptsToU64 (f + 56#64) .full fBuf ∗ ptsToU64 (f + 72#64) .full snWriteAddr ∗
               ptsToU64 (f + 88#64) .full fBuf ∗ ptsToU64 (f + 96#64) .full (BitVec.ofNat 64 fBufSize) ∗
               ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
               ptsToU64 (f + 152#64) .full cookieAddr ∗
               ptsTo fBuf .full buffered ∗
               ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) ∗
               SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed) ⊢
              (if (BitVec.ofNat 64 srcBytes.length).ule
                    (fBuf + BitVec.ofNat 64 fBufSize - (fBuf + BitVec.ofNat 64 buffered.length)) = true then
                wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased ext { tlsBase := 0#64 } zigFwritex_l2 ab fnPost fnPost (fun o _ => onExit o) 3
                  [Val.int .w64 (fBuf + BitVec.ofNat 64 buffered.length), Val.int .w64 f, Val.int .w64 s,
                   Val.int .w64 (BitVec.ofNat 64 srcBytes.length)]
              else
                wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased ext { tlsBase := 0#64 } zigFwritex_l2 ab fnPost fnPost (fun o _ => onExit o) 2
                  [Val.int .w64 f, Val.int .w64 s, Val.int .w64 (BitVec.ofNat 64 srcBytes.length)]) := by
          intro flushed buffered mode hApp hInv
          subst hApp
          have hAvailLt : fBufSize - buffered.length < 2 ^ 64 := by
            have := hInv.2.1; omega
          rw [bv64_sub_add_ofNat fBuf hInv.2.2.1 (by have := hInv.2.1; omega)]
          by_cases hFits : srcBytes.length ≤ fBufSize - buffered.length
          · have hCond : ((BitVec.ofNat 64 srcBytes.length).ule
                (BitVec.ofNat 64 (fBufSize - buffered.length))) = true := by
              rw [BitVec.ule, bv64_toNat_ofNat_lt hSrcLt, bv64_toNat_ofNat_lt hAvailLt]
              exact decide_eq_true hFits
            simp only [hCond, ↓reduceIte]
            prog_enter
            prog_steps
            have hSplitU : ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) =
                (ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) srcBytes.length ∗
                 ptsToUninit (fBuf + BitVec.ofNat 64 (buffered.length + srcBytes.length))
                   (fBufSize - (buffered.length + srcBytes.length))) := by
              have h := AtomSep.ptsToUninit_split (fBuf + BitVec.ofNat 64 buffered.length)
                srcBytes.length (fBufSize - buffered.length - srcBytes.length)
                (by have := hInv.2.1; have := hInv.2.2.1
                    have hAdd : (fBuf + BitVec.ofNat 64 buffered.length).toNat = fBuf.toNat + buffered.length := by
                      rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                    omega)
              rw [Nat.add_sub_cancel' hFits, bv64_add_ofNat_add', Nat.sub_sub] at h
              exact h
            have hCallMemcpy : ext.calls 1 3 (memcpyV4Spec 3 dq srcBytes) :=
              Arm64EnvCtx.withCall_hasCall_self _ 1 3 _
            rw [hSplitU]
            prog_ext_call! hCallMemcpy => r1
            · exact ⟨by rw [bv64_toNat_ofNat_lt hSrcLt],
                by rw [bv64_toNat_ofNat_lt hSrcLt]
                   have := hInv.2.1; have := hInv.2.2.1
                   have hAdd : (fBuf + BitVec.ofNat 64 buffered.length).toNat = fBuf.toNat + buffered.length := by
                     rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                   omega,
                by rw [bv64_toNat_ofNat_lt hSrcLt]; omega⟩
            · prog_steps
              dsimp only [fnPost, postFn, Val.encodeLE, Val.as64, Val.asInt, ptsToU64, matchGprList]
              rw [bv64_add_ofNat_add']
              have hPackOwn : (ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
                  ptsTo (f + 32#64) .full (leBytes64 (fBuf + BitVec.ofNat 64 fBufSize)) ∗
                  ptsTo (f + 40#64) .full (leBytes64 (fBuf + BitVec.ofNat 64 (buffered.length + srcBytes.length))) ∗
                  ptsTo (f + 56#64) .full (leBytes64 fBuf) ∗
                  ptsTo (f + 72#64) .full (leBytes64 snWriteAddr) ∗
                  ptsTo (f + 88#64) .full (leBytes64 fBuf) ∗
                  ptsTo (f + 96#64) .full (leBytes64 (BitVec.ofNat 64 fBufSize)) ∗
                  ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
                  ptsTo (f + 152#64) .full (leBytes64 cookieAddr) ∗
                  ptsTo fBuf .full buffered ∗
                  ptsTo (fBuf + BitVec.ofNat 64 buffered.length) .full srcBytes ∗
                  ptsToUninit (fBuf + BitVec.ofNat 64 (buffered.length + srcBytes.length))
                    (fBufSize - (buffered.length + srcBytes.length)) ∗
                  SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed) ⊢
                  SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                    true (flushed ++ buffered ++ srcBytes) := by
                unfold SnFileOwn SnFileRaw
                refine Entails.trans ?_ (sepExists_intro _ flushed)
                refine Entails.trans ?_ (sepExists_intro _ (buffered ++ srcBytes))
                refine pure_sepConj_intro_left (by simp [List.append_assoc]) ?_
                refine Entails.trans ?_ (sepExists_intro _ mode)
                refine pure_sepConj_intro_left
                  ⟨hInv.1, hInv.2.1, by simp; omega, fun h => by cases h⟩ ?_
                rw [List.length_append]
                have hJoin := ptsTo_append (addr := fBuf) (dq := .full) (bs1 := buffered) (bs2 := srcBytes)
                  (by have := hInv.2.1; omega)
                rw [hJoin]
                sep_perm
              refine Entails.trans (by sep_perm)
                (pure_sepConj_intro_left rfl (sepConj_mono (Entails.refl (ptsTo s dq srcBytes)) hPackOwn))
          · have hCond : ((BitVec.ofNat 64 srcBytes.length).ule
                (BitVec.ofNat 64 (fBufSize - buffered.length))) = false := by
              rw [BitVec.ule, bv64_toNat_ofNat_lt hSrcLt, bv64_toNat_ofNat_lt hAvailLt]
              exact decide_eq_false (by omega)
            simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            prog_enter
            prog_steps
            have hRepackOwn : (ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
                ptsToU64 (f + 32#64) .full (fBuf + BitVec.ofNat 64 fBufSize) ∗
                ptsToU64 (f + 40#64) .full (fBuf + BitVec.ofNat 64 buffered.length) ∗
                ptsToU64 (f + 56#64) .full fBuf ∗ ptsToU64 (f + 72#64) .full snWriteAddr ∗
                ptsToU64 (f + 88#64) .full fBuf ∗ ptsToU64 (f + 96#64) .full (BitVec.ofNat 64 fBufSize) ∗
                ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
                ptsToU64 (f + 152#64) .full cookieAddr ∗
                ptsTo fBuf .full buffered ∗
                ptsToUninit (fBuf + BitVec.ofNat 64 buffered.length) (fBufSize - buffered.length) ∗
                SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed) ⊢
                SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                  true (flushed ++ buffered) := by
              unfold SnFileOwn SnFileRaw
              refine Entails.trans ?_ (sepExists_intro _ flushed)
              refine Entails.trans ?_ (sepExists_intro _ buffered)
              refine pure_sepConj_intro_left rfl ?_
              refine Entails.trans ?_ (sepExists_intro _ mode)
              exact pure_sepConj_intro_left hInv (Entails.refl _)
            have hIndSnWrite : arm64V4Arch.hasCallInd ext snWriteAddr 0 snWriteV4Spec :=
              Arm64EnvCtx.withCallInd_hasCallInd_self _ snWriteAddr 0 snWriteV4Spec
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono (Entails.refl (ptsTo s dq srcBytes)) hRepackOwn) ?_)
            prog_ind_call! hIndSnWrite => r0
            rw [sepConj_emp]
            dsimp only [fnPost, postFn, Val.as64, Val.asInt, matchGprList]
            refine pure_sepConj_elim_left fun hr0 => ?_
            refine pure_sepConj_intro_left hr0 ?_
            exact sepConj_mono (Entails.refl _) (snFileRaw_to_own (List.append_nil _))
        cases towriteDone
        · dsimp only [SnFileOwn, SnFileRaw]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hSrc, ⟨flushed, ⟨buffered, [pure hApp,
            ⟨mode, [pure hInv, hFlags, hRposRend, hWend, hWpos, hWbase, hWrite, hBuf, hBufSz,
              hMode, hLbf, hCookie, hBufInit, hBufUninit, hCookOwn]⟩]⟩⟩]
          have hBufNil : buffered = [] := hInv.2.2.2 trivial
          subst hBufNil
          rw [List.append_nil] at hApp; subst hApp
          ipm exit
          prog_steps
          have hPackFalse : (ptsToU32 f .full 0#32 ∗ ptsToU128 (f + 8#64) .full 0#128 ∗
              ptsToU64 (f + 32#64) .full 0#64 ∗ ptsToU64 (f + 40#64) .full 0#64 ∗
              ptsToU64 (f + 56#64) .full 0#64 ∗ ptsToU64 (f + 72#64) .full snWriteAddr ∗
              ptsToU64 (f + 88#64) .full fBuf ∗ ptsToU64 (f + 96#64) .full (BitVec.ofNat 64 fBufSize) ∗
              ptsToU32 (f + 136#64) .full mode ∗ ptsToU32 (f + 144#64) .full 0xffffffff#32 ∗
              ptsToU64 (f + 152#64) .full cookieAddr ∗
              ptsTo fBuf .full [] ∗ ptsToUninit (fBuf + BitVec.ofNat 64 0) (fBufSize - 0) ∗
              SnCookieOwn cookieAddr outBuf dummyAddr bufCap tail flushed) ⊢
              SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                false flushed := by
            unfold SnFileOwn SnFileRaw
            refine Entails.trans ?_ (sepExists_intro _ flushed)
            refine Entails.trans ?_ (sepExists_intro _ [])
            refine pure_sepConj_intro_left (by simp) ?_
            refine Entails.trans ?_ (sepExists_intro _ mode)
            exact pure_sepConj_intro_left ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun _ => rfl⟩ (Entails.refl _)
          have hCallTowrite : ext.calls 0 1 towriteV4Spec :=
            Arm64EnvCtx.withCall_hasCall_prev (Arm64EnvCtx.withCall_hasCall_self _ 0 1 _)
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono (Entails.refl (ptsTo s dq srcBytes)) hPackFalse) ?_)
          prog_ext_call! hCallTowrite => r0
          ipm enter as [[pure hr0, hFileTrue], hSrc]
          ipm exit
          prog_steps
          have hr0' : (r0.truncate 32 == 0#32) = true := by rw [hr0]; decide
          simp only [hr0', ↓reduceIte]
          prog_enter
          refine Entails.trans (by sep_perm : _ ⊢
            SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail true flushed ∗
            ptsTo s dq srcBytes) ?_
          dsimp only [SnFileOwn, SnFileRaw]
          simp only [↓reduceIte]
          ipm enter as [⟨flushed', ⟨buffered', [pure hApp',
            ⟨mode', [pure hInv', hFlags', hRposRend', hWend', hWpos', hWbase', hWrite',
              hBuf', hBufSz', hMode', hLbf', hCookie', hBufInit', hBufUninit', hCookOwn']⟩]⟩⟩, hSrc]
          ipm exit
          prog_steps
          exact Entails.trans (by sep_perm) (hPostTowrite flushed' buffered' mode' hApp' hInv')
        · dsimp only [SnFileOwn, SnFileRaw]
          simp only [↓reduceIte]
          ipm enter as [hSrc, ⟨flushed, ⟨buffered, [pure hApp,
            ⟨mode, [pure hInv, hFlags, hRposRend, hWend, hWpos, hWbase, hWrite, hBuf, hBufSz,
              hMode, hLbf, hCookie, hBufInit, hBufUninit, hCookOwn]⟩]⟩⟩]
          ipm exit
          prog_steps
          have hWendNe : ((fBuf + BitVec.ofNat 64 fBufSize) == 0#64) = false := by
            exact beq_false_of_ne (bv64_add_ne_zero_of_ne_zero hInv.1 hInv.2.1)
          simp only [hWendNe, Bool.false_eq_true, ↓reduceIte]
          prog_enter
          prog_steps
          exact Entails.trans (by sep_perm) (hPostTowrite flushed buffered mode hApp hInv)
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen)

/-! ## 4. `pad` (`zigPadAtom`, `39` insns, `384` B stack) -/

private theorem list_replicate_add {α : Type _} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem bv32_zeroExtend64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_trunc32_zeroExtend64_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem bv64_mask255_trunc8 (cv : BitVec 64) :
    ((cv.truncate 32 &&& 0xff#32).zeroExtend 64).truncate 8 = cv.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, (by omega : i < 32),
    (by omega : i < 64), decide_true, Bool.true_and]
  have h255 : (0xff#32).getLsbD i = true := by
    have : ∀ j : Fin 8, (0xff#32).getLsbD j.1 = true := by decide
    exact this ⟨i, hi⟩
  rw [h255, Bool.and_true]

private theorem snFileOwn_expose_flag0
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (td : Bool) (acc : List (BitVec 8)) :
    SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail td acc ⊢
      ptsTo fAddr .full [0#8] ∗
      (ptsTo fAddr .full [0#8] -∗
        SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail td acc) := by
  have hFlagSplit : ptsToU32 fAddr .full 0#32 =
      (ptsTo fAddr .full [0#8] ∗ ptsTo (fAddr + 1#64) .full [0#8, 0#8, 0#8]) := by
    unfold ptsToU32
    have h0 : leBytes32 0#32 = [0#8] ++ [0#8, 0#8, 0#8] := by decide
    rw [h0, ptsTo_append (by decide)]
    rfl
  unfold SnFileOwn SnFileRaw
  refine sepExists_elim fun flushed => sepExists_elim fun buffered =>
    pure_sepConj_elim_left fun hApp => sepExists_elim fun mode =>
      pure_sepConj_elim_left fun hInv => ?_
  rw [hFlagSplit]
  refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ buffered)
  refine pure_sepConj_intro_left hApp ?_
  refine Entails.trans ?_ (sepExists_intro _ mode)
  refine pure_sepConj_intro_left hInv ?_
  sep_perm

private def memsetV4Spec (ccId : CallConvId) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [dst, _, len] =>
          ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst len.toNat
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, c, len], [r0] =>
          ptsTo dst .full (List.replicate len.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private theorem fnSpecAt_memsetV4Spec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {sn : Nat}
    (hSn : 16 ≤ sn)
    (hOk : AbiCallOk onExit entry ctx (zigMemsetUninitSpec)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 sn .sysv) (memsetV4Spec ccId)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 3) (nRets := 1) (stackNeed := sn) hSn
    (fun rb => by dsimp only [zigMemsetUninitSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigMemsetUninitSpec, aapcs64GprVals]; exact Entails.refl _)
    hOk

private def fwritexV4Spec (ccId : CallConvId)
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8)))
    (td : Bool) (curAcc chunk : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [s, l, f] =>
          ⌜s = srcAddr ∧ l = BitVec.ofNat 64 chunk.length ∧ f = fAddr ∧
            chunk.length < 2 ^ 64 ∧ srcAddr.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
          ptsTo srcAddr .full chunk ∗
          SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
            td curAcc
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
          ⌜r0 = BitVec.ofNat 64 chunk.length⌝ ∗
          ptsTo srcAddr .full chunk ∗
          SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
            true (curAcc ++ chunk)
      | _ => ⌜False⌝)

/-- ProofLib V5 (`MidProg`) verification of Zig 0.17.1 / musl 1.2.5 `pad(f, c, w, l, fl)`:
    no-op when `fl & (LEFT_ADJ|ZERO_PAD) ≠ 0` or `l ≥ w`; otherwise writes `w - l` copies of `c`
    in 256-byte chunks via `memset` + `__fwritex`. -/
public theorem zig_pad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPadAtom pl)
    (hVen : ∀ off, pl.veneerAt zigPadAtom.id off = none)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
    (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (towriteDone : Bool)
    (acc : List (BitVec 8)) (c : BitVec 8) (w l fl : BitVec 32)
    (hFwritex : ∀ (srcAddr : BitVec 64) (dq : Dfrac) (td : Bool) (curAcc chunk : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (zigFwritexSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf srcAddr
          fBufSize bufCap tail dq td curAcc chunk)) :
    AbiCallOk onExit (pl.atomAddr zigPadAtom.id) ctx
      (zigPadSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        towriteDone acc c w l fl) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "memset"
    | 1 => pl.symAddr "__fwritex"
    | 2 => pl.atomAddr zigPadAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat
    | 0 => 16
    | 1 => 80
    | 2 => 384
    | _ => 0
  let ext0 := Arm64EnvCtx.empty symAddr zigPad_ccTable
  let ext1 := ext0.withCall 0 1 (memsetV4Spec 1)
  let ext : Arm64EnvCtx := ext1.withCallFam 1 1
    (fun (p : BitVec 64 × Bool × List (BitVec 8) × List (BitVec 8)) =>
      fwritexV4Spec 1 fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf p.1
        fBufSize bufCap tail p.2.1 p.2.2.1 p.2.2.2)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr zigPad_ccTable stackOf)
      (by rfl) (by rfl) (fnSpecAt_memsetV4Spec (ccId := 1) (sn := 16) (Nat.le_refl 16) hMemset)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf :=
    arm64ExtSound_withCallFam hExt1 (by rfl) (by rfl) (fun p =>
      fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1) (stackNeed := 80)
        (Nat.le_refl 80)
        (fun rb => by dsimp only [zigFwritexSpec, aapcs64GprVals]; exact Entails.refl _)
        (fun rb rb' => by dsimp only [zigFwritexSpec, aapcs64GprVals]; exact Entails.refl _)
        (hFwritex p.1 .full p.2.1 p.2.2.1 p.2.2.2))
  let prog : MidProg := MidProg.empty.add 2
    { fn := zigPad_l2, cc := 0,
      abPred := FrameChunksAbLayout zigPad_hints.frameSize zigPad_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf :=
    (arm64ProgLinked_empty hExtSound).add (by rfl) (fun envCtx hSym hInd hConv hEnv => by
      have hLs := zigPad_lowerSoundWith onExit pl ctx envCtx 80
        (fun d => stackOf d.sym) hCode (veneers_of_none hVen)
        (by intro d hd; simp only [zigPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> simp [stackOf])
        (by
          intro desc calleeCc sig spec hMem hLk hSig hCall
          simp only [zigPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnv 0 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hEnv 1 1 calleeCc sig spec hLk hSig hCall)
      exact hLs)
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [f, cv, wv, lv, flv] =>
      ⌜f = fAddr ∧ cv.truncate 8 = c ∧ wv.truncate 32 = w ∧
        lv.truncate 32 = l ∧ flv.truncate 32 = fl ∧
        w.toNat < 2 ^ 31 ∧ l.toNat < 2 ^ 31⌝ ∗
      SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        towriteDone acc
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    match rs with
    | [] =>
      let n := zigPadLen w l fl
      SnFileOwn fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
        (towriteDone || decide (0 < n)) (acc ++ List.replicate n c)
    | _ => ⌜False⌝
  have hSym2 : pl.atomAddr zigPadAtom.id = ext.symAddr 2 := rfl
  rw [hSym2]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 5) (nRets := 0)
    hLinked rfl (Nat.le_refl 384) preFn postFn
    (fun rb => by dsimp only [zigPadSpec, preFn, aapcs64GprVals]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [zigPadSpec, postFn, aapcs64GprVals]; exact Entails.refl _)
    (fun xs hLen => by
      match xs with
      | [f, cv, wv, lv, flv] =>
        dsimp only [preFn]
        refine Entails.trans (sepConj_elim_r' _ _) ?_
        refine pure_sepConj_elim_left fun hPre => ?_
        rcases hPre with ⟨rfl, hCv, hWv, hLv, hFlv, hWLt, hLLt⟩
        prog_inline
        intro ab _
        prog_steps
        rw [hWv, hLv]
        by_cases hLe : w.toNat ≤ l.toNat
        · have hSle : w.sle l = true := by
            rw [BitVec.sle]
            have hw : w.toInt = (w.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
            have hl : l.toInt = (l.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
            rw [hw, hl]; exact decide_eq_true (by omega)
          simp only [hSle, ↓reduceIte]
          prog_enter
          prog_steps
          dsimp only [postFn, zigPadLen, matchGprList]
          have hPad0 : ((fl &&& 0x12000#32) ≠ 0#32 ∨ w.toNat ≤ l.toNat) := Or.inr hLe
          simp only [hPad0, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.or_false,
            List.replicate_zero, List.append_nil]
          exact Entails.trans (by sep_perm) (bupd_intro _)
        · have hSle : w.sle l = false := by
            rw [BitVec.sle]
            have hw : w.toInt = (w.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
            have hl : l.toInt = (l.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
            rw [hw, hl]; exact decide_eq_false (by omega)
          simp only [hSle, Bool.false_eq_true, ↓reduceIte]
          prog_enter
          prog_steps
          rw [hFlv]
          have hMask : (fl &&& 0x1e000#32) &&& 0xffff3fff#32 = fl &&& 0x12000#32 := by
            rw [BitVec.and_assoc]; rfl
          rw [hMask]
          by_cases hFl : (fl &&& 0x12000#32) ≠ 0#32
          · have hNe : ((fl &&& 0x12000#32) != 0#32) = true := bne_iff_ne.mpr hFl
            simp only [hNe, ↓reduceIte]
            prog_enter
            prog_steps
            dsimp only [postFn, zigPadLen, matchGprList]
            have hPad0 : ((fl &&& 0x12000#32) ≠ 0#32 ∨ w.toNat ≤ l.toNat) := Or.inl hFl
            simp only [hPad0, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.or_false,
              List.replicate_zero, List.append_nil]
            exact Entails.trans (by sep_perm) (bupd_intro _)
          · have hFlEq : fl &&& 0x12000#32 = 0#32 := Classical.not_not.mp hFl
            have hEq : ((fl &&& 0x12000#32) != 0#32) = false := by rw [hFlEq]; decide
            simp only [hEq, Bool.false_eq_true, ↓reduceIte]
            prog_enter
            prog_steps
            have hAllocaSplit :
                (SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                  towriteDone acc ∗
                 midAllocaRes AtomSep.IPM.instIpmLogicAtomSep zigPad_l2.allocas ab) =
                (SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                  towriteDone acc ∗
                 (⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 256 ∗ emp)) := rfl
            rw [hAllocaSplit]
            ipm enter as [hFile, [pure hAbNoWrap, hPadBuf, _hEmp]]
            ipm exit
            let rem0 := w.toNat - l.toNat
            let fillLen := min rem0 256
            have hSub32 : w - l = BitVec.ofNat 32 rem0 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
              have : 2 ^ 32 - l.toNat + w.toNat = 2 ^ 32 + rem0 := by omega
              rw [this, Nat.add_mod_left]
            have hRem0Pos : 0 < rem0 := by omega
            have hRem0Lt : rem0 < 2 ^ 31 := by omega
            have hFillLe : fillLen ≤ 256 := Nat.min_le_right _ _
            have hFillVal : (if (w - l).ult 0x100#32 = true then w - l else 0x100#32) =
                BitVec.ofNat 32 fillLen := by
              rw [hSub32, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              change (if decide (rem0 < 256) = true then BitVec.ofNat 32 rem0 else 0x100#32) =
                BitVec.ofNat 32 fillLen
              by_cases hlt : rem0 < 256
              · simp [hlt, fillLen, Nat.min_eq_left (by omega : rem0 ≤ 256)]
              · simp [hlt, fillLen, Nat.min_eq_right (by omega : 256 ≤ rem0)]
            rw [hFillVal]
            have hZeroExtFill : (BitVec.ofNat 32 fillLen).zeroExtend 64 = BitVec.ofNat 64 fillLen :=
              bv32_zeroExtend64_ofNat (by omega)
            rw [hZeroExtFill]
            have hPadSplit : ptsToUninit (ab 0) 256 =
                (ptsToUninit (ab 0) (BitVec.ofNat 64 fillLen).toNat ∗
                 ptsToUninit (ab 0 + BitVec.ofNat 64 fillLen) (256 - fillLen)) := by
              have h := AtomSep.ptsToUninit_split (ab 0) fillLen (256 - fillLen) (by omega)
              rw [Nat.add_sub_cancel' hFillLe] at h
              rw [bv64_toNat_ofNat_lt (by omega)]
              exact h
            have hCallMemset : ext.calls 0 1 (memsetV4Spec 1) :=
              Or.inr (Arm64EnvCtx.withCall_hasCall_self _ 0 1 _)
            rw [hPadSplit]
            prog_ext_call! hCallMemset => rMem
            · rw [bv64_toNat_ofNat_lt (by omega)]; omega
            · rw [bv64_toNat_ofNat_lt (by omega), bv64_mask255_trunc8, hCv]
              prog_steps
              let fnPost : List Val → SepProp := fun rets =>
                |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep zigPad_l2.allocas ab ∗
                  matchGprList 0 rets (postFn [f, cv, wv, lv, flv]))
              have hPadLenEq : zigPadLen w l fl = rem0 := by
                unfold zigPadLen
                have hCond : ¬ ((fl &&& 0x12000#32) ≠ 0#32 ∨ w.toNat ≤ l.toNat) := by
                  intro h; rcases h with h1 | h2; exact hFl h1; exact hLe h2
                simp [hCond, rem0]
              have hTail : ∀ (rem : Nat) (td' : Bool) (curAcc : List (BitVec 8)),
                  rem ≤ fillLen →
                  curAcc ++ List.replicate rem c = acc ++ List.replicate rem0 c →
                  (SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                    td' curAcc ∗
                   ptsTo (ab 0) .full (List.replicate fillLen c) ∗
                   ptsToUninit (ab 0 + BitVec.ofNat 64 fillLen) (256 - fillLen)) ⊢
                  wpBlockTerm (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                    .erased ext { tlsBase := 0#64 } zigPad_l2 ab fnPost fnPost (fun o _ => onExit o) 6
                    [Val.int .w64 (BitVec.ofNat 64 rem), Val.int .w64 f] := by
                intro rem td' curAcc hRemLe hAccEq
                prog_enter
                refine Entails.trans (sepConj_mono
                  (snFileOwn_expose_flag0 f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize
                    bufCap tail td' curAcc) (Entails.refl _)) ?_
                prog_steps
                have hBit5 : (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) =
                    false := by decide
                simp only [hBit5, Bool.false_eq_true, ↓reduceIte]
                prog_enter
                prog_steps
                have hRestFile : (ptsTo f .full [0#8] ∗
                    (ptsTo f .full [0#8] -∗ SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr
                      fBuf fBufSize bufCap tail td' curAcc)) ⊢
                    SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                      td' curAcc := by
                  rw [sepConj_comm]; exact sepImp_mp _ _
                have hRepSplit : ptsTo (ab 0) .full (List.replicate fillLen c) =
                    (ptsTo (ab 0) .full (List.replicate rem c) ∗
                     ptsTo (ab 0 + BitVec.ofNat 64 rem) .full (List.replicate (fillLen - rem) c)) := by
                  have hApp := ptsTo_append (addr := ab 0) (dq := .full)
                    (bs1 := List.replicate rem c) (bs2 := List.replicate (fillLen - rem) c)
                    (by simp; omega)
                  rw [List.length_replicate, ← list_replicate_add, Nat.add_sub_cancel' hRemLe] at hApp
                  exact hApp
                rw [hRepSplit]
                refine Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono hRestFile (Entails.refl _)) ?_)
                have hCallFw : ext.calls 1 1 (fwritexV4Spec 1 f snWriteAddr cookieAddr outBuf
                    dummyAddr fBuf (ab 0) fBufSize bufCap tail td' curAcc (List.replicate rem c)) :=
                  Arm64EnvCtx.withCallFam_self _ 1 1 _ (ab 0, td', curAcc, List.replicate rem c)
                have hLenRep : (List.replicate rem c).length = rem := List.length_replicate
                rw [bv64_trunc32_zeroExtend64_ofNat (n := rem) (by omega)]
                prog_ext_call! hCallFw => rFw
                · exact ⟨rfl, by rw [hLenRep], rfl, by rw [hLenRep]; omega, by rw [hLenRep]; omega⟩
                · prog_steps
                  dsimp only [fnPost, postFn, matchGprList]
                  rw [hPadLenEq, hAccEq]
                  simp only [hRem0Pos, decide_true, Bool.or_true]
                  have hJoinRep : (ptsTo (ab 0) .full (List.replicate rem c) ∗
                      ptsTo (ab 0 + BitVec.ofNat 64 rem) .full (List.replicate (fillLen - rem) c)) ⊢
                      ptsTo (ab 0) .full (List.replicate fillLen c) := by
                    rw [hRepSplit]; exact Entails.refl _
                  have hDownPad : (ptsTo (ab 0) .full (List.replicate fillLen c) ∗
                      ptsToUninit (ab 0 + BitVec.ofNat 64 fillLen) (256 - fillLen)) ⊢
                      |==> ptsToUninit (ab 0) 256 := by
                    have h := ptsTo_downgrade_merge_uninit (ab 0) (List.replicate fillLen c) 256
                      (by rw [List.length_replicate]; exact hFillLe)
                    rwa [List.length_replicate] at h
                  have hDownPad' := Entails.trans (sepConj_mono hJoinRep (Entails.refl _)) hDownPad
                  refine Entails.trans (by sep_perm)
                    (Entails.trans (sepConj_mono hDownPad' (Entails.refl _))
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                  change (ptsToUninit (ab 0) 256 ∗ _) ⊢
                    ((⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 256 ∗ emp) ∗
                     SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                       true (acc ++ List.replicate rem0 c))
                  refine Entails.trans (by sep_perm : _ ⊢
                    ptsToUninit (ab 0) 256 ∗
                    SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                      true (acc ++ List.replicate rem0 c))
                    (sepConj_mono (pure_sepConj_intro_left hAbNoWrap (by sep_perm)) (Entails.refl _))
              rw [hSub32, bv32_zeroExtend64_ofNat (by omega)]
              by_cases hLt256 : rem0 < 256
              · have hCond : ((BitVec.ofNat 32 rem0).ult 256#32) = true := by
                  rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  exact decide_eq_true hLt256
                simp only [hCond, ↓reduceIte]
                exact Entails.trans (by sep_perm) (hTail rem0 towriteDone acc
                  (by simp [fillLen, Nat.min_eq_left (by omega : rem0 ≤ 256)]) rfl)
              · have hGe256 : 256 ≤ rem0 := by omega
                have hCond : ((BitVec.ofNat 32 rem0).ult 256#32) = false := by
                  rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  exact decide_eq_false hLt256
                simp only [hCond, Bool.false_eq_true, ↓reduceIte]
                have hFill256 : fillLen = 256 := Nat.min_eq_right hGe256
                let loopInv : Nat → List Val → SepProp := fun n args =>
                  ∃ₛ (rem : Nat) (td' : Bool) (curAcc : List (BitVec 8)),
                    ⌜args = [Val.int .w64 (BitVec.ofNat 64 rem), Val.int .w64 f] ∧
                      rem / 256 = n ∧ 256 ≤ rem ∧ rem < 2 ^ 31 ∧
                      curAcc ++ List.replicate rem c = acc ++ List.replicate rem0 c⌝ ∗
                    SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                      td' curAcc ∗
                    ptsTo (ab 0) .full (List.replicate fillLen c) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 fillLen) (256 - fillLen)
                have hLoop := wpBlockTerm_loop_gen
                  (A := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 })
                  (fn := zigPad_l2) (ab := ab) (post := fnPost) (tailPost := fnPost)
                  (onExit := fun o _ => onExit o) 3 loopInv (by
                    intro n args ih
                    dsimp only [loopInv]
                    refine sepExists_elim fun rem => sepExists_elim fun td' =>
                      sepExists_elim fun curAcc => pure_sepConj_elim_left fun hLoopP => ?_
                    rcases hLoopP with ⟨rfl, hDiv, hRemGe, hRemLt, hAccEq⟩
                    prog_enter
                    refine Entails.trans (sepConj_mono
                      (snFileOwn_expose_flag0 f snWriteAddr cookieAddr outBuf dummyAddr fBuf
                        fBufSize bufCap tail td' curAcc) (Entails.refl _)) ?_
                    prog_steps
                    have hBit5 : (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) =
                        false := by decide
                    simp only [hBit5, Bool.false_eq_true, ↓reduceIte]
                    prog_enter
                    prog_steps
                    have hRestFile : (ptsTo f .full [0#8] ∗
                        (ptsTo f .full [0#8] -∗ SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr
                          fBuf fBufSize bufCap tail td' curAcc)) ⊢
                        SnFileOwn f snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail
                          td' curAcc := by
                      rw [sepConj_comm]; exact sepImp_mp _ _
                    refine Entails.trans (by sep_perm)
                      (Entails.trans (sepConj_mono hRestFile (Entails.refl _)) ?_)
                    have hCallFw : ext.calls 1 1 (fwritexV4Spec 1 f snWriteAddr cookieAddr outBuf
                        dummyAddr fBuf (ab 0) fBufSize bufCap tail td' curAcc (List.replicate 256 c)) :=
                      Arm64EnvCtx.withCallFam_self _ 1 1 _ (ab 0, td', curAcc, List.replicate 256 c)
                    have hLen256 : (List.replicate 256 c).length = 256 := List.length_replicate
                    rw [hFill256]
                    prog_ext_call! hCallFw => rFw
                    · exact ⟨rfl, by rw [hLen256], rfl, by rw [hLen256]; omega, by rw [hLen256]; omega⟩
                    · prog_steps
                      let rem' := rem - 256
                      have hSubStep : (BitVec.ofNat 64 rem).truncate 32 - 256#32 =
                          BitVec.ofNat 32 rem' := by
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                        dsimp only [rem']; omega
                      have hAccNext : (curAcc ++ List.replicate 256 c) ++ List.replicate rem' c =
                          acc ++ List.replicate rem0 c := by
                        rw [List.append_assoc, ← list_replicate_add, Nat.add_sub_cancel' hRemGe]
                        exact hAccEq
                      rw [hSubStep, bv32_zeroExtend64_ofNat (by dsimp only [rem']; omega)]
                      by_cases hNext : 256 ≤ rem'
                      · have hHi : ((255#32).ult (BitVec.ofNat 32 rem')) = true := by
                          simp only [BitVec.ult, BitVec.toNat_ofNat]
                          exact decide_eq_true (by dsimp only [rem']; omega)
                        simp only [hHi, ↓reduceIte]
                        refine Entails.trans ?_ (ih (rem' / 256)
                          [Val.int .w64 (BitVec.ofNat 64 rem'), Val.int .w64 f] (by dsimp only [rem']; omega))
                        dsimp only [loopInv]
                        refine Entails.trans ?_ (sepExists_intro _ rem')
                        refine Entails.trans ?_ (sepExists_intro _ true)
                        refine Entails.trans ?_ (sepExists_intro _ (curAcc ++ List.replicate 256 c))
                        refine pure_sepConj_intro_left ⟨rfl, rfl, hNext, by dsimp only [rem']; omega, hAccNext⟩ ?_
                        rw [hFill256]
                        sep_perm
                      · have hHi : ((255#32).ult (BitVec.ofNat 32 rem')) = false := by
                          simp only [BitVec.ult, BitVec.toNat_ofNat]
                          exact decide_eq_false (by dsimp only [rem']; omega)
                        simp only [hHi, Bool.false_eq_true, ↓reduceIte]
                        refine Entails.trans ?_ (hTail rem' true (curAcc ++ List.replicate 256 c)
                          (by rw [hFill256]; omega) hAccNext)
                        rw [hFill256]
                        sep_perm)
                refine Entails.trans ?_ (hLoop (rem0 / 256)
                  [Val.int .w64 (BitVec.ofNat 64 rem0), Val.int .w64 f])
                dsimp only [loopInv]
                refine Entails.trans ?_ (sepExists_intro _ rem0)
                refine Entails.trans ?_ (sepExists_intro _ towriteDone)
                refine Entails.trans ?_ (sepExists_intro _ acc)
                refine pure_sepConj_intro_left ⟨rfl, rfl, hGe256, hRem0Lt, rfl⟩ ?_
                sep_perm
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hLen)

end

end VerifiedLibraries.Musl.Snprintf.Zig
