/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4
import VerifiedLibraries.Musl.Proofs.Floatscan.TailAllocaBridge
import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanPrefix
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatParse
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatIngest
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatScale
import VerifiedLibraries.Musl.Proofs.Floatscan.DecfloatRound

/-!
# End-to-End Machine-Code Verification of musl `__floatscan`

Composes the three independently verified ProofLib V5 phases of musl's `__floatscan`
(`1,203` insns, `292` blocks, `8,368`-byte stack frame):

1. **Phase 1 (`FloatscanPrefix` + `DecfloatParse` + `DecfloatIngest`)**: `bEntry` (`0`) through
   whitespace skip, sign, `inf`/`nan`, `hexfloat` tail-call (`bHexfloatTail = 28`), direct returns
   (`bRet = 105`), `decfloat` digit ingestion, `scanexp`, fast paths, and partial-limb padding
   (`bStripZeros = 187`).
2. **Phase 2 (`DecfloatScale`)**: `bStripZeros` (`187`) through base-`10^9` ring-buffer trailing-zero
   strip, `rp % 9` alignment, left shifts, and right shifts (`bAssemble4 = 254`).
3. **Phase 3 (`DecfloatRound`)**: `bAssemble4` (`254`) through 4-limb `binary128` assembly, denormal
   clamping, rounding bias / `fmodl`, tail adjustment, `ERANGE`, local-alloca reclamation, and
   `scalbnl` tail-call (`bScalbnlTail = 290`).

Lifts the closed `wpFnTerm` proof through `TailAllocaBridge` (`arm64AtomBridge_l1_tpidrWithTailAlloca`
and `fnSpecAt_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr`) and placement transport to export
`floatscan_of_callees_codeAtom_ok` and `floatscan_of_callees_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

section Internal

/-! ## 1. Phase 1 + 2 + 3 Composition (`wp_floatscan_l2`) -/

private theorem floatscanWpBlk_bAssemble4_bupd_elim {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {e2_64 xa_64 z_64 bits_64 a_64 : BitVec 64} :
    (|==> FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
      [Val.int .w64 e2_64, Val.int .w64 xa_64, Val.int .w64 z_64,
       Val.int .w64 bits_64, Val.int .w64 a_64] tailPost) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post bAssemble4
      [Val.int .w64 e2_64, Val.int .w64 xa_64, Val.int .w64 z_64,
       Val.int .w64 bits_64, Val.int .w64 a_64] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx, bAssemble4]
  have hBlk : floatscan_l2.blocks[254]? = some (floatscan_l2.blocks[254]'(by decide +kernel)) :=
    List.getElem?_eq_getElem (by decide +kernel)
  refine Entails.trans
    (bupd_mono (wpBlockTerm_elim arm64V4Arch .erased
      (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } floatscan_l2 ab post tailPost (fun o _ => onExit o) 254 _)) ?_
  refine Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased
      (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } floatscan_l2 ab post tailPost (fun o _ => onExit o) 254 _)
  dsimp only [wpBlockStep]
  rw [hBlk]
  change (|==> (emp ∗ wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [.call 2 3 [0], .isaRaw 835 [0, 0]]
      [Val.int .w64 0#64, Val.int .w32 0#32, Val.int .w32 0#32, Val.int .w32 0#32,
       Val.int .w64 a_64, Val.int .w64 bits_64, Val.int .w64 z_64, Val.int .w64 xa_64, Val.int .w64 e2_64] _)) ⊢
    (emp ∗ wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [.call 2 3 [0], .isaRaw 835 [0, 0]]
      [Val.int .w64 0#64, Val.int .w32 0#32, Val.int .w32 0#32, Val.int .w32 0#32,
       Val.int .w64 a_64, Val.int .w64 bits_64, Val.int .w64 z_64, Val.int .w64 xa_64, Val.int .w64 e2_64] _)
  refine Entails.trans (bupd_mono (by sep_perm : (emp ∗ _) ⊢ _)) ?_
  refine Entails.trans fs_wpOps_call_bupd (by sep_perm)

private theorem floatscanRodataMem_dup_p10s (symAddr : SymId → BitVec 64) :
    floatscanRodataMem symAddr ⊢
      ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ floatscanRodataMem symAddr := by
  have hDup : floatscanRodataMem symAddr ⊢ floatscanRodataMem symAddr ∗ floatscanRodataMem symAddr := by
    rw [← pers_dup (floatscanRodataMem symAddr)]; exact Entails.refl _
  refine Entails.trans hDup (sepConj_mono ?_ (Entails.refl _))
  unfold floatscanRodataMem
  exact Entails.trans (by sep_perm : _ ⊢ ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ _)
    (sepConj_elim_left _ _)

private theorem wp_bAssemble4_to_floatscanPost {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    {pos consAfter : Nat} {shcnt : BitVec 64} {oldErrno prec pok : BitVec 32} {dq : Dfrac}
    {arrR : List (BitVec 32)} {aR zR : Nat} {bits emin sign e2R : BitVec 32}
    (hP3Pre : DecfloatPhase3Pre arrR aR zR bits emin sign e2R)
    (hConsLt : pos + consAfter < bs.length)
    (hPureEq : floatscanPure muslF128Ops (bs.drop pos) prec pok =
      (let t := decfloatRound muslF128Ops arrR aR zR bits emin sign e2R
       { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false })) :
    let retPost : List Val → SepProp :=
      fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
        floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets)
    let tailPost : List Val → SepProp :=
      fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets
    let Fscale : SepProp :=
      ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
      (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
      floatscanRodataMem symAddr ∗
      tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
      shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
      ptsTo bufPtr dq bs
    (decfloatScaleStack (ab 0) bits arrR ∗
     ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ Fscale) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost bAssemble4
        [Val.int .w64 (e2R.zeroExtend 64),
         Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 zR),
         Val.int .w64 (bits.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 aR)] tailPost := by
  dsimp only
  have haLt : aR < 2048 := hP3Pre.2.1.1
  have hzLt : zR < 2048 := hP3Pre.2.1.2.1
  let Ffile : SepProp :=
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  have hPullBupd :
      (decfloatScaleStack (ab 0) bits arrR ∗
       ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗
       (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
        (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
        floatscanRodataMem symAddr ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
        ptsTo bufPtr dq bs)) ⊢
      |==> (Ffile ∗
        (decfloatHandoffStack (ab 0) bits emin sign arrR ∗
         floatscanRodataMem symAddr ∗
         tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝)) := by
    dsimp only [Ffile, decfloatHandoffStack]
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
        (decfloatScaleStack (ab 0) bits arrR ∗
         floatscanRodataMem symAddr ∗
         tpidrOwn .discarded tp ∗
         ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
         ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
         shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
           bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
         ptsTo bufPtr dq bs ∗
         ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_elim_left _ (ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes))
    sep_perm
  refine Entails.trans hPullBupd (Entails.trans (bupd_mono ?_) floatscanWpBlk_bAssemble4_bupd_elim)
  have hRound := wp_decfloatRound_bAssemble4 onExit symAddr fPtr bufPtr tp bs ab
    (retPost := fun _ => ⌜False⌝) oldErrno
    arrR aR zR bits emin sign e2R
    (e2R.zeroExtend 64) ((ringGet arrR aR).zeroExtend 64)
    (BitVec.ofNat 64 zR) (bits.zeroExtend 64) (BitVec.ofNat 64 aR)
    hP3Pre
    (by apply BitVec.eq_of_toNat_eq; simp)
    (by apply BitVec.eq_of_toNat_eq; simp)
    (by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : zR < 2 ^ 32)])
    (by apply BitVec.eq_of_toNat_eq; simp)
    (by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : aR < 2 ^ 32)])
  refine Entails.trans (sepConj_mono (Entails.refl Ffile) hRound) ?_
  unfold FloatscanWpBlk FloatscanBlockCtx.wpBlk floatscanMidCtx
  refine Entails.trans (wpBlockTerm_frame Ffile) ?_
  refine wpBlockTerm_mono_sep (fun rets => ?_) (fun rets => ?_)
  · exact Entails.trans (by sep_perm : Ffile ∗ ⌜False⌝ ⊢ ⌜False⌝ ∗ Ffile)
      (pure_sepConj_elim_left False.elim)
  · refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    dsimp only [floatscanPost, decfloatRoundPost, Ffile]
    match rets with
    | [Val.v128 rv] =>
      rw [hPureEq]
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = (decfloatRound muslF128Ops arrR aR zR bits emin sign e2R).1⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hrv => ?_
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
      refine Entails.trans
        (sepConj_mono
          (pure_intro (show rv = (decfloatRound muslF128Ops arrR aR zR bits emin sign e2R).1 ∧
            pos + consAfter < bs.length from ⟨hrv, hConsLt⟩))
          (Entails.refl _)) ?_
      sep_perm
    | [] | [.int _ _] | [.bool _] =>
      dsimp only
      exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _)
        (pure_sepConj_elim_left False.elim)
    | a :: _ :: _ =>
      cases a <;> (try rename_i w _; cases w) <;> (
        dsimp only
        exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _)
          (pure_sepConj_elim_left False.elim))

private theorem decfloatTail_elim
    {α : Type _}
    (fA : List (BitVec 32) × Nat × Nat × BitVec 32)
    (fL : List (BitVec 32) → Nat → Nat → BitVec 32 → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32)
    (fR : List (BitVec 32) → Nat → Nat → BitVec 32 → BitVec 32 → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32)
    (g : List (BitVec 32) → Nat → Nat → BitVec 32 → α)
    (Q : α → Prop)
    (P : List (BitVec 32) → Nat → Nat → BitVec 32 → Prop)
    (hQ : Q (let (arrA, aA, zA, rpA) := fA
             let (arrL, aL, zL, rpL, e2L) := fL arrA aA zA rpA
             let (arrR, aR, zR, _, e2R) := fR arrL aL zL rpL e2L
             g arrR aR zR e2R))
    (h : ∀ arrR aR zR e2R, Q (g arrR aR zR e2R) → P arrR aR zR e2R) :
    let (arrA, aA, zA, rpA) := fA
    let (arrL, aL, zL, rpL, e2L) := fL arrA aA zA rpA
    let (arrR, aR, zR, _, e2R) := fR arrL aL zL rpL e2L
    P arrR aR zR e2R := by
  rcases fA with ⟨arrA, aA, zA, rpA⟩
  dsimp only at hQ ⊢
  rcases hL : fL arrA aA zA rpA with ⟨arrL, aL, zL, rpL, e2L⟩
  rw [hL] at hQ; dsimp only at hQ ⊢
  rcases hR : fR arrL aL zL rpL e2L with ⟨arrR, aR, zR, _, e2R⟩
  rw [hR] at hQ; dsimp only at hQ ⊢
  exact h arrR aR zR e2R hQ

private theorem wp_floatscan_l2 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64}
    {pos : Nat} {shcnt prec64 pok64 : BitVec 64} {oldErrno : BitVec 32} {dq : Dfrac}
    (hValid : ShStringValid bufPtr bs pos) :
    (allocaRes floatscan_l2.allocas ab ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
       bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
     ptsTo bufPtr dq bs ∗
     floatscanRodataMem symAddr) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
          floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets))
        bEntry [.int .w64 fPtr, .int .w64 prec64, .int .w64 pok64]
        (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (prec64.truncate 32) (pok64.truncate 32) dq rets) (some dq) := by
  refine wp_floatscan_phase1 hValid ?_
  intro arrP kP rp64 kP64 bits emin sign consAfter prec pok hP2Pre hrpMsb hkP64 hConsLt hPureEq
  let retPost : List Val → SepProp :=
    fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
      floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets)
  let tailPost : List Val → SepProp :=
    fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno prec pok dq rets
  let Fscale : SepProp :=
    ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
    (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
    floatscanRodataMem symAddr ∗
    tpidrOwn .discarded tp ∗
    ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
    shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
      bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
    ptsTo bufPtr dq bs
  have hPrep :
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatScaleStack (ab 0) bits arrP ∗
       (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
       floatscanRodataMem symAddr ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
       shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + consAfter)) 0xffffffffffffffff#64
         bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
       ptsTo bufPtr dq bs) ⊢
      (decfloatScaleStack (ab 0) bits arrP ∗
       ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ Fscale) := by
    refine Entails.trans (by sep_perm : _ ⊢ floatscanRodataMem symAddr ∗ _) ?_
    refine Entails.trans (sepConj_mono (floatscanRodataMem_dup_p10s symAddr) (Entails.refl _)) ?_
    dsimp only [Fscale]; sep_perm
  refine Entails.trans hPrep ?_
  refine decfloatScale_wp (onExit := onExit) (symAddr := symAddr) (fPtr := fPtr) (bufPtr := bufPtr)
    (tp := tp) (bs := bs) (ab := ab) (post := retPost) (tailPost := tailPost) (F := Fscale)
    hP2Pre rfl hrpMsb hkP64 ?_
  exact decfloatTail_elim
    (decfloatAlign9 arrP (decfloatStripZeros arrP kP) (rp64.truncate 32))
    (fun arrA aA zA rpA => decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000)
    (fun arrL aL zL rpL e2L => decfloatShiftRightFuel arrL aL zL rpL e2L 60000)
    (fun arrR aR zR e2R => decfloatRound muslF128Ops arrR aR zR bits emin sign e2R)
    (fun t =>
      floatscanPure muslF128Ops (bs.drop pos) prec pok =
        { retVal := t.1, consumed := consAfter, errnoOpt := t.2, didResetShlim := false })
    (fun arrR aR zR e2R =>
      DecfloatPhase3Pre arrR aR zR bits emin sign e2R →
      decfloatScaleStack (ab 0) bits arrR ∗
        ptsTo (symAddr symP10s) .discarded decfloatP10sCanonAtom.bytes ∗ Fscale ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost bAssemble4
          [Val.int .w64 (e2R.zeroExtend 64),
           Val.int .w64 ((ringGet arrR aR).zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 zR),
           Val.int .w64 (bits.zeroExtend 64),
           Val.int .w64 (BitVec.ofNat 64 aR)] tailPost)
    hPureEq
    (fun arrR aR zR e2R hEq hP3Pre =>
      wp_bAssemble4_to_floatscanPost (onExit := onExit) (symAddr := symAddr)
        (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (ab := ab)
        (pos := pos) (consAfter := consAfter) (shcnt := shcnt) (oldErrno := oldErrno)
        (prec := prec) (pok := pok) (dq := dq) hP3Pre hConsLt hEq)

/-! ## 2. Canonical `FnSpecAt` via `TailAllocaBridge` -/

private def fsV4Spec (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (pos : Nat) (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (dq : Dfrac := .discarded) : V4CallSpec SepProp where
  cc := 0
  pre
    | [Val.int .w64 x0, Val.int .w64 _, Val.int .w64 _] =>
        ⌜x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
          bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
        ptsTo bufPtr dq bs
    | _ => ⌜False⌝
  post
    | [Val.int .w64 _, Val.int .w64 x1, Val.int .w64 x2], [Val.v128 rv] =>
        let res := floatscanPure muslF128Ops (bs.drop pos) (x1.truncate 32) (x2.truncate 32)
        let rpos' := bufPtr + BitVec.ofNat 64 (pos + res.consumed)
        let shcnt' := if res.didResetShlim then bufPtr - rpos' else shcnt
        ⌜rv = res.retVal ∧ pos + res.consumed < bs.length⌝ ∗
        tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
        shFileMem fPtr rpos' 0xffffffffffffffff#64 bufPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
        ptsTo bufPtr dq bs
    | _, _ => ⌜False⌝

private def fsExpectedCalleeTarget (sym : SymId) : Option (TargetRef × CallConvId) :=
  match sym with
  | 0  => some (.sym "__shgetc" false, 1)
  | 1  => some (.atom hexfloatCanonId 0, 2)
  | 2  => some (.sym "__floatsitf" false, 3)
  | 3  => some (.sym "__extendsftf2" false, 4)
  | 4  => some (.sym "___errno_location" false, 5)
  | 5  => some (.sym "__shlim" false, 6)
  | 6  => some (.atom scanexpCanonId 0, 7)
  | 7  => some (.sym "__floatunsitf" false, 3)
  | 8  => some (.sym "__multf3" false, 8)
  | 10 => some (.sym "__extenddftf2" false, 4)
  | 13 => some (.sym "__divtf3" false, 8)
  | 15 => some (.sym "__addtf3" false, 8)
  | 16 => some (.sym "scalbn" false, 9)
  | 17 => some (.sym "copysignl" false, 8)
  | 18 => some (.sym "fmodl" false, 8)
  | 19 => some (.sym "__subtf3" false, 8)
  | 21 => some (.sym "__netf2" false, 10)
  | 23 => some (.sym "fabsl" false, 4)
  | 25 => some (.sym "__getf2" false, 10)
  | 26 => some (.sym "__eqtf2" false, 10)
  | 27 => some (.sym "scalbnl" false, 9)
  | _  => none

private def fsCheckCalleeDesc (d : Arm64AtomCalleeDesc) : Bool :=
  match fsExpectedCalleeTarget d.sym with
  | some (tgt, ccId) =>
      decide (d.target = tgt ∧ d.addend = 0 ∧ d.ccId = ccId ∧
        d.stackNeed = 0 ∧ d.flavor = .sysv)
  | none => false

private theorem floatscan_hints_callees_check :
    floatscan_hints.callees.all fsCheckCalleeDesc = true := by decide

private def fsExpectedDataRefTarget (sym : SymId) : Option TargetRef :=
  match sym with
  | 9  => some (.atom cst16LdblMaxCanonId 0)
  | 11 => some (.atom cst16LdblMinCanonId 0)
  | 12 => some (.atom decfloatP10sCanonId 0)
  | 14 => some (.atom cst16OneE9CanonId 0)
  | 20 => some (.atom cst16ZeroCanonId 0)
  | 22 => some (.atom cst16OneCanonId 0)
  | 24 => some (.atom cst16EpsCanonId 0)
  | _  => none

private def fsCheckDataRefDesc (d : Arm64DataRefDesc) : Bool :=
  match fsExpectedDataRefTarget d.sym with
  | some tgt => decide (d.target = tgt ∧ d.addend = 0 ∧ d.symAddend = 0)
  | none => false

private theorem floatscan_hints_dataRefs_check :
    floatscan_hints.dataRefs.all fsCheckDataRefDesc = true := by decide

private def fsCheckSymDesc (d : Arm64AtomSymDesc) : Bool :=
  match fsExpectedDataRefTarget d.sym with
  | some tgt => decide (d.target = tgt ∧ d.addend = 0)
  | none => false

private theorem floatscan_hints_syms_check :
    floatscan_hints.syms.all fsCheckSymDesc = true := by decide

private theorem floatscan_callee_resolve (pl : LinkPlacement) (d : Arm64AtomCalleeDesc)
    (hd : d ∈ floatscan_hints.callees) :
    d.stackNeed = 0 ∧ d.flavor = .sysv ∧
    pl.isUndefWeakTarget d.target = false ∧
    pl.resolveTarget d.target d.addend = floatscanCanonSymAddr pl d.sym := by
  have hChk := List.all_eq_true.mp floatscan_hints_callees_check d hd
  unfold fsCheckCalleeDesc at hChk
  cases hExp : fsExpectedCalleeTarget d.sym with
  | none => rw [hExp] at hChk; cases hChk
  | some p =>
    rcases p with ⟨tgt, ccId⟩
    rw [hExp] at hChk
    rcases of_decide_eq_true hChk with ⟨hTgt, hAdd, _, hStk, hFlav⟩
    refine ⟨hStk, hFlav, ?_, ?_⟩
    · rw [hTgt]
      unfold fsExpectedCalleeTarget at hExp
      split at hExp <;> cases hExp <;> rfl
    · rw [hTgt, hAdd]
      unfold fsExpectedCalleeTarget at hExp
      split at hExp <;> (try rename_i hSym; try rw [hSym]) <;> cases hExp <;>
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, floatscanCanonSymAddr]

private theorem floatscan_of_callees_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded floatscanCanonAtom pl)
    (hRodata : ctx ⊢ FloatscanRodataBundle.canon.loaded pl)
    (hVen : ctx ⊢ AtomVeneersLoaded floatscanCanonAtom pl)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hexfloatStack scanexpStack fmodlStack scalbnlStack : Nat)
    (hScanexpStack : scanexpStack ≤ Nat.max 320 (Nat.max hexfloatStack (Nat.max fmodlStack scalbnlStack)))
    {dq : Dfrac}
    (C : FloatscanCallees onExit ctx (floatscanCanonSymAddr pl) fPtr bufPtr tp bs
      hexfloatStack scanexpStack fmodlStack scalbnlStack dq) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr floatscanCanonAtom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.x 0, .x 1, .x 2], retLocs := [.v 0],
          stackNeed := floatscanStackNeed hexfloatStack fmodlStack scalbnlStack, flavor := .sysv }
        (fsV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq)) := by
  let maxCalleeStack := Nat.max 320 (Nat.max hexfloatStack (Nat.max fmodlStack scalbnlStack))
  let stackOf := floatscanStackOf hexfloatStack scanexpStack fmodlStack scalbnlStack
  let isTailSym : SymId → Bool := fun s => s == symHexfloat || s == symScalbnl
  let envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx :=
    fun ab => floatscanMachTailEnvCtx onExit ctx (floatscanCanonSymAddr pl) fPtr bufPtr tp bs stackOf ab dq
  have hNonTail := arm64ExtSound_floatscanEnvCtxNonTail C
  have hLowerL1 :
      Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr floatscanCanonAtom.id) ctx
        envCtx floatscan_cc (floatscanStackNeed hexfloatStack fmodlStack scalbnlStack) .sysv
        (FrameChunksAbLayout floatscan_hints.frameSize floatscan_hints.chunks) floatscan_l1 := by
    refine arm64AtomBridge_l1_tpidrWithTailAlloca onExit floatscanCanonAtom pl ctx
      floatscan_ccTable floatscan_cc isTailSym floatscan_hints floatscan_l1
      envCtx maxCalleeStack (fun d => stackOf d.sym) (tailAllocStack := fun d => stackOf d.sym)
      rfl (fun _ hl => by simpa [floatscan_cc, aapcs64CallConv] using hl)
      hCode hVen floatscan_atom_ok (by decide) rfl
      (fun d hd => (floatscan_callee_resolve pl d hd).1)
      (by decide +kernel) (by decide +kernel)
      (hStackLe := fun d hd hNot => by
        have h320 : 320 ≤ maxCalleeStack := Nat.le_max_left _ _
        have hFmod : fmodlStack ≤ maxCalleeStack :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hChk := List.all_eq_true.mp floatscan_hints_callees_check d hd
        unfold fsCheckCalleeDesc at hChk
        cases hExp : fsExpectedCalleeTarget d.sym with
        | none => rw [hExp] at hChk; cases hChk
        | some p =>
          unfold fsExpectedCalleeTarget at hExp
          split at hExp <;> (try rename_i hSym; try rw [hSym] at hNot ⊢) <;> cases hExp <;>
            simp only [isTailSym, symHexfloat, symScalbnl, stackOf, floatscanStackOf, shlimStackNeed] at hNot ⊢ <;>
            (try cases hNot) <;> omega)
      (hTailAllocStackLe := fun d hd hTail => by
        have hHexLe : hexfloatStack ≤ maxCalleeStack :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hScalLe : scalbnlStack ≤ maxCalleeStack :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hChk := List.all_eq_true.mp floatscan_hints_callees_check d hd
        unfold fsCheckCalleeDesc at hChk
        cases hExp : fsExpectedCalleeTarget d.sym with
        | none => rw [hExp] at hChk; cases hChk
        | some p =>
          unfold fsExpectedCalleeTarget at hExp
          split at hExp <;> (try rename_i hSym; try rw [hSym] at hTail ⊢) <;> cases hExp <;>
            simp only [isTailSym, symHexfloat, symScalbnl, stackOf, floatscanStackOf] at hTail ⊢ <;>
            (try cases hTail) <;>
            (have hFr : floatscan_hints.frameSize = 8368 := rfl; rw [hFr]; omega))
      (hCalls := fun ab desc calleeCc sig spec _ hd hNot hCc hSig hCall => by
        have hRes := floatscan_callee_resolve pl desc hd
        have hOrF : ((desc.sym == symHexfloat) || (desc.sym == symScalbnl)) = false := by
          simpa only [isTailSym, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_true] using hNot
        have hNotHex : (desc.sym == symHexfloat) = false := (Bool.or_eq_false_iff.mp hOrF).1
        have hNotScal : (desc.sym == symScalbnl) = false := (Bool.or_eq_false_iff.mp hOrF).2
        have hMachCall :
            (machEnvCtx onExit ctx (floatscanEnvCtxNonTail (floatscanCanonSymAddr pl) fPtr bufPtr tp bs (some dq))
              stackOf .sysv).calls desc.sym desc.ccId spec := by
          dsimp only [envCtx, floatscanMachTailEnvCtx] at hCall
          rw [hNotHex, hNotScal] at hCall
          exact hCall
        refine ⟨hRes.2.2.1, ?_⟩
        rw [hRes.2.2.2]
        rw [hRes.2.1] at hSig
        exact machEnvCtx_fnSpecAt hCc hSig hMachCall)
      (hTailAllocCalls := fun ab desc calleeCc sig spec _ hd hTail hCc hSig hCall => by
        have hRes := floatscan_callee_resolve pl desc hd
        dsimp only [isTailSym] at hTail
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hTail
        rcases hTail with hHex | hScal
        · -- `symHexfloat = 1` (`cc = 2`)
          have hCall' : desc.ccId = 2 ∧ ∃ p, spec =
              V4CallSpec.withTailAlloca floatscan_l2.allocas ab
                (fsHexfloatV4Spec fPtr bufPtr tp bs p dq) := by
            dsimp only [envCtx, floatscanMachTailEnvCtx] at hCall
            rw [hHex] at hCall
            simpa only [beq_self_eq_true, ↓reduceIte] using hCall
          rcases hCall' with ⟨hCcId, p, rfl⟩
          refine ⟨hRes.2.2.1, fsHexfloatV4Spec fPtr bufPtr tp bs p dq, ?_, ?_, ?_⟩
          · intro args
            dsimp only [V4CallSpec.withTailAlloca]
            have hA : floatscan_l2.allocas = floatscan_l1.allocas := rfl
            rw [hA]
            exact bupd_frame_r _ _
          · intro _ _; exact Entails.refl _
          · rw [hRes.2.2.2, hHex]
            let sHex : CallSig :=
              { argLocs := [.x 0, .x 1, .x 2, .x 3, .x 4], retLocs := [.v 0],
                stackNeed := hexfloatStack, flavor := .sysv }
            have hSigEq : sig = sHex := by
              rw [hCcId] at hCc
              rw [hRes.2.1, hHex] at hSig
              dsimp only [stackOf, floatscanStackOf] at hSig
              simp only [floatscan_ccTable] at hCc
              cases hCc
              change some sHex = some sig at hSig
              injection hSig with hEq
              exact hEq.symm
            rw [hSigEq]
            exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 5 0 0 1 false)
              (stackNeed := hexfloatStack) (v4Spec := fsHexfloatV4Spec fPtr bufPtr tp bs p dq)
              rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (C.hHexfloat p.1 p.2.1 p.2.2)
        · -- `symScalbnl = 27` (`cc = 9`)
          have hCall' : desc.ccId = 9 ∧ spec =
              V4CallSpec.withTailAlloca floatscan_l2.allocas ab fsScalbnlV4Spec := by
            dsimp only [envCtx, floatscanMachTailEnvCtx] at hCall
            rw [hScal] at hCall
            have hNe : (symScalbnl == symHexfloat) = false := rfl
            rw [hNe] at hCall
            simpa only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] using hCall
          rcases hCall' with ⟨hCcId, rfl⟩
          refine ⟨hRes.2.2.1, fsScalbnlV4Spec, ?_, ?_, ?_⟩
          · intro args
            dsimp only [V4CallSpec.withTailAlloca]
            have hA : floatscan_l2.allocas = floatscan_l1.allocas := rfl
            rw [hA]
            exact bupd_frame_r _ _
          · intro _ _; exact Entails.refl _
          · rw [hRes.2.2.2, hScal]
            let sScal : CallSig :=
              { argLocs := [.x 0, .v 0], retLocs := [.v 0],
                stackNeed := scalbnlStack, flavor := .sysv }
            have hSigEq : sig = sScal := by
              rw [hCcId] at hCc
              rw [hRes.2.1, hScal] at hSig
              dsimp only [stackOf, floatscanStackOf] at hSig
              simp only [floatscan_ccTable] at hCc
              cases hCc
              change some sScal = some sig at hSig
              injection hSig with hEq
              exact hEq.symm
            rw [hSigEq]
            exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 1 0 1 1 false)
              (stackNeed := scalbnlStack) (v4Spec := fsScalbnlV4Spec)
              rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              C.hScalbnl)
      (hDataRefs := fun ab desc _ hd => by
        have hChk := List.all_eq_true.mp floatscan_hints_dataRefs_check desc hd
        unfold fsCheckDataRefDesc at hChk
        cases hExp : fsExpectedDataRefTarget desc.sym with
        | none => rw [hExp] at hChk; cases hChk
        | some tgt =>
          rw [hExp] at hChk
          rcases of_decide_eq_true hChk with ⟨hTgt, hAdd, hSymAdd⟩
          rw [hTgt, hAdd, hSymAdd]
          unfold fsExpectedDataRefTarget at hExp
          split at hExp <;> (try rename_i hSym; try rw [hSym]) <;> cases hExp <;>
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, floatscanCanonSymAddr,
              envCtx, floatscanMachTailEnvCtx])
      (hSyms := fun ab desc _ hd => by
        have hChk := List.all_eq_true.mp floatscan_hints_syms_check desc hd
        unfold fsCheckSymDesc at hChk
        cases hExp : fsExpectedDataRefTarget desc.sym with
        | none => rw [hExp] at hChk; cases hChk
        | some tgt =>
          rw [hExp] at hChk
          rcases of_decide_eq_true hChk with ⟨hTgt, hAdd⟩
          rw [hTgt, hAdd]
          unfold fsExpectedDataRefTarget at hExp
          split at hExp <;> (try rename_i hSym; try rw [hSym]) <;> cases hExp <;>
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, floatscanCanonSymAddr,
              envCtx, floatscanMachTailEnvCtx])
      (hNoPlainTailAlloca := Or.inr (Or.inl (by decide)))
  refine fnSpecAt_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr
    (l2Hints := ProofLib.V4.L2.L2Hints.default) (cfg := { tlsBase := 0#64 }) (tp := tp)
    (spec := fsV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq)
    rfl ?_ hLowerL1 (by decide +kernel) ?_
    (hRo := fun _ _ h => by cases h)
    (hRaw := ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
  · intro args
    dsimp only [fsV4Spec]
    split
    · have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
        rw [← pers_dup (tpidrOwn .discarded tp)]; exact Entails.refl _
      exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hDup (Entails.refl _)))
        (by sep_perm)
    · exact Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)
  · intro args ab _
    dsimp only [fsV4Spec]
    split
    · rename_i v0 v1 v2
      refine Entails.trans (by sep_perm : _ ⊢ ⌜v0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hv0, hValid⟩ => ?_
      subst v0
      have hRo : ctx ⊢ floatscanRodataMem (floatscanCanonSymAddr pl) :=
        Entails.trans hRodata (floatscanRodataBundle_canon_loaded_to_mem pl)
      have hL2Eq : ProofLib.V4.L2.raiseFn .erased floatscan_l1 ProofLib.V4.L2.L2Hints.default = floatscan_l2 := rfl
      rw [hL2Eq]
      refine Entails.trans (sepConj_mono hRo (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          allocaRes floatscan_l2.allocas ab ∗
          tpidrOwn .discarded tp ∗
          ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
          shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
            bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
          ptsTo bufPtr dq bs ∗
          floatscanRodataMem (floatscanCanonSymAddr pl)) ?_
      refine Entails.trans
        (wp_floatscan_l2 (onExit := onExit) (symAddr := floatscanCanonSymAddr pl)
          (fPtr := fPtr) (bufPtr := bufPtr) (tp := tp) (bs := bs) (ab := ab)
          (pos := pos) (shcnt := shcnt) (prec64 := v1) (pok64 := v2) (oldErrno := oldErrno)
          (dq := dq) hValid) ?_
      have hPostEq :
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (v1.truncate 32) (v2.truncate 32) dq rets)) =
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗
            (fsV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
              [Val.int .w64 fPtr, Val.int .w64 v1, Val.int .w64 v2] rets)) := by
        funext rets
        rcases rets with _ | ⟨val, _ | _⟩
        · rfl
        · cases val <;> rfl
        · cases val <;> (try rename_i w _; cases w) <;> rfl
      have hTailEq :
          (fun rets => |==> floatscanPost fPtr bufPtr tp bs pos shcnt oldErrno (v1.truncate 32) (v2.truncate 32) dq rets) =
          (fun rets => |==>
            (fsV4Spec fPtr bufPtr tp bs pos shcnt oldErrno dq).post
              [Val.int .w64 fPtr, Val.int .w64 v1, Val.int .w64 v2] rets) := by
        funext rets
        rcases rets with _ | ⟨val, _ | _⟩
        · rfl
        · cases val <;> rfl
        · cases val <;> (try rename_i w _; cases w) <;> rfl
      dsimp only [fsV4Spec] at hPostEq hTailEq
      rw [← hPostEq, ← hTailEq]
      exact wpFnTerm_floatscan_to_machTailEnv (stackOf := stackOf) (ab := ab) hNonTail
        [.int .w64 fPtr, .int .w64 v1, .int .w64 v2]
    · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)

end Internal

/-! ## 3. Placement-Transported Theorems (`floatscan_of_callees_codeAtom_ok`, `floatscan_of_callees_sym_ok`) -/

public section

/-- Verified `__floatscan(FILE *f, int prec, int pok)` over caller-supplied `CodeAtom`,
    `hexfloatId`, `scanexpId`, and `FloatscanRodataBundle`, parameterized over callee `AbiCallOk`
    contracts for `hexfloat`, `scanexp`, `__shlim`, `___errno_location`, and the `16` IEEE-754
    `binary128` / math helpers (`__shgetc` is dead under `ShStringValid` and discharged
    internally). -/
theorem floatscan_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (floatscanAtom : CodeAtom) (hexfloatId scanexpId : AtomId) (rodata : FloatscanRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded floatscanAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt floatscanAtom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hexfloatStack : Nat := hexfloatStackNeed)
    (scanexpStack : Nat := scanexpStackNeed)
    (fmodlStack : Nat := 624)
    (scalbnlStack : Nat := 336)
    {dq : Dfrac}
    (hHexfloat : ∀ p sh err, AbiCallOk onExit (pl.atomAddr hexfloatId) ctx
      (hexfloatSpec fPtr bufPtr tp bs p sh err hexfloatStack dq) .sysv)
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32) .sysv)
    (hExtendsftf2 : AbiCallOk onExit (pl.symAddr "__extendsftf2") ctx (fsExtendsftf2Spec 32) .sysv)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0) .sysv)
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos rend buf) .sysv)
    (hScanexp : ∀ p sh, AbiCallOk onExit (pl.atomAddr scanexpId) ctx
      (scanexpSpec fPtr bufPtr bs p sh scanexpStack dq) .sysv)
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32) .sysv)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256) .sysv)
    (hExtenddftf2 : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32) .sysv)
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320) .sysv)
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160) .sysv)
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0) .sysv)
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48) .sysv)
    (hFmodl : AbiCallOk onExit (pl.symAddr "fmodl") ctx (fsFmodSpec fmodlStack) .sysv)
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144) .sysv)
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48) .sysv)
    (hFabsl : AbiCallOk onExit (pl.symAddr "fabsl") ctx (fsFabslSpec 32) .sysv)
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48) .sysv)
    (hEqtf2 : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fsCmpLeSpec 48) .sysv)
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec scalbnlStack) .sysv)
    (hScanexpStack : scanexpStack ≤ Nat.max 320 (Nat.max hexfloatStack (Nat.max fmodlStack scalbnlStack)) := by omega)
    (hMatch : matchesFloatscan floatscanAtom hexfloatId scanexpId rodata = true := by decide) :
    AbiCallOk onExit (pl.atomAddr floatscanAtom.id) ctx
      (floatscanSpec fPtr bufPtr tp bs pos shcnt oldErrno
        (floatscanStackNeed hexfloatStack fmodlStack scalbnlStack) dq) .sysv := by
  unfold matchesFloatscan FloatscanRodataBundle.matches at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCodeMatch, ⟨⟨⟨⟨⟨⟨hP10sM, hOneE9M⟩, hZeroM⟩, hOneM⟩, hEpsM⟩, hMinM⟩, hMaxM⟩⟩
  let idMap := floatscanIdMap floatscanAtom.id hexfloatId scanexpId rodata
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded floatscanCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hRo' : ctx ⊢ FloatscanRodataBundle.canon.loaded pl' := by
    unfold FloatscanRodataBundle.loaded FloatscanRodataBundle.canon
    have hTrans : rodata.loaded pl ⊢
        RODataAtomLoaded decfloatP10sCanonAtom pl' ∗
        RODataAtomLoaded cst16OneE9CanonAtom pl' ∗
        RODataAtomLoaded cst16ZeroCanonAtom pl' ∗
        RODataAtomLoaded cst16OneCanonAtom pl' ∗
        RODataAtomLoaded cst16EpsCanonAtom pl' ∗
        RODataAtomLoaded cst16LdblMinCanonAtom pl' ∗
        RODataAtomLoaded cst16LdblMaxCanonAtom pl' := by
      unfold FloatscanRodataBundle.loaded
      exact sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hP10sM)
        (sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hOneE9M)
        (sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hZeroM)
        (sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hOneM)
        (sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hEpsM)
        (sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate hMinM)
          (roDataAtomLoaded_of_matchesRODataAtomTemplate hMaxM))))))
    exact Entails.trans hrodata hTrans
  have hIdCode : idMap floatscanCanonAtom.id = floatscanAtom.id := by
    change idMap floatscanCanonId = floatscanAtom.id
    simp [idMap, floatscanIdMap]
  have hIdHex : idMap hexfloatCanonId = hexfloatId := by
    simp [idMap, floatscanIdMap, hexfloatCanonId, floatscanCanonId]
  have hIdScanexp : idMap scanexpCanonId = scanexpId := by
    simp [idMap, floatscanIdMap, scanexpCanonId, hexfloatCanonId, floatscanCanonId]
  have hVen' : ctx ⊢ AtomVeneersLoaded floatscanCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap floatscanCanonAtom.id) off = none
    rw [hIdCode]
    exact hven off
  have hCallees : FloatscanCallees onExit ctx (floatscanCanonSymAddr pl') fPtr bufPtr tp bs
      hexfloatStack scanexpStack fmodlStack scalbnlStack dq := {
    hHexfloat := fun p sh err => by
      change AbiCallOk onExit (pl.atomAddr (idMap hexfloatCanonId)) ctx _ _
      rw [hIdHex]; exact hHexfloat p sh err
    hFloatsitf := hFloatsitf
    hExtendsftf2 := hExtendsftf2
    hErrnoLocation := hErrno
    hShlim := hShlim
    hScanexp := fun p sh => by
      change AbiCallOk onExit (pl.atomAddr (idMap scanexpCanonId)) ctx _ _
      rw [hIdScanexp]; exact hScanexp p sh
    hFloatunsitf := hFloatunsitf
    hMultf3 := hMul
    hExtenddftf2 := hExtenddftf2
    hDivtf3 := hDiv
    hAddtf3 := hAdd
    hScalbn := hScalbn
    hCopysignl := hCopysignl
    hFmodl := hFmodl
    hSubtf3 := hSub
    hNetf2 := hNetf2
    hFabsl := hFabsl
    hGetf2 := hGetf2
    hEqtf2 := hEqtf2
    hScalbnl := hScalbnl
  }
  have hFn := floatscan_of_callees_canon_fnSpecAt (pl := pl') hCode' hRo' hVen'
    fPtr bufPtr tp bs pos shcnt oldErrno hexfloatStack scanexpStack fmodlStack scalbnlStack
    hScanexpStack hCallees
  have hAddr : pl'.atomAddr floatscanCanonAtom.id = pl.atomAddr floatscanAtom.id := by
    change pl.atomAddr (idMap floatscanCanonAtom.id) = pl.atomAddr floatscanAtom.id
    rw [hIdCode]
  rw [hAddr] at hFn
  exact abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _) hFn

/-- Symbol-addressed wrapper for `floatscan_of_callees_codeAtom_ok`. -/
theorem floatscan_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {floatscanAtom : CodeAtom} (hexfloatId scanexpId : AtomId) (rodata : FloatscanRodataBundle)
    (hsym : pl.symAddr "__floatscan" = pl.atomAddr floatscanAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded floatscanAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt floatscanAtom.id off = none)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8)) (pos : Nat)
    (shcnt : BitVec 64) (oldErrno : BitVec 32)
    (hexfloatStack : Nat := hexfloatStackNeed)
    (scanexpStack : Nat := scanexpStackNeed)
    (fmodlStack : Nat := 624)
    (scalbnlStack : Nat := 336)
    {dq : Dfrac}
    (hHexfloat : ∀ p sh err, AbiCallOk onExit (pl.atomAddr hexfloatId) ctx
      (hexfloatSpec fPtr bufPtr tp bs p sh err hexfloatStack dq) .sysv)
    (hFloatsitf : AbiCallOk onExit (pl.symAddr "__floatsitf") ctx (fsFloatsitfSpec 32) .sysv)
    (hExtendsftf2 : AbiCallOk onExit (pl.symAddr "__extendsftf2") ctx (fsExtendsftf2Spec 32) .sysv)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctx (fsErrnoLocationSpec tp 0) .sysv)
    (hShlim : ∀ rpos rend buf, AbiCallOk onExit (pl.symAddr "__shlim") ctx
      (shlimSpec fPtr rpos rend buf) .sysv)
    (hScanexp : ∀ p sh, AbiCallOk onExit (pl.atomAddr scanexpId) ctx
      (scanexpSpec fPtr bufPtr bs p sh scanexpStack dq) .sysv)
    (hFloatunsitf : AbiCallOk onExit (pl.symAddr "__floatunsitf") ctx (fsFloatunsitfSpec 32) .sysv)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fsMulSpec 256) .sysv)
    (hExtenddftf2 : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (fsExtenddftf2Spec 32) .sysv)
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fsDivSpec 320) .sysv)
    (hAdd : AbiCallOk onExit (pl.symAddr "__addtf3") ctx (fsAddSpec 160) .sysv)
    (hScalbn : AbiCallOk onExit (pl.symAddr "scalbn") ctx (fsScalbnSpec 0) .sysv)
    (hCopysignl : AbiCallOk onExit (pl.symAddr "copysignl") ctx (fsCopysignlSpec 48) .sysv)
    (hFmodl : AbiCallOk onExit (pl.symAddr "fmodl") ctx (fsFmodSpec fmodlStack) .sysv)
    (hSub : AbiCallOk onExit (pl.symAddr "__subtf3") ctx (fsSubSpec 144) .sysv)
    (hNetf2 : AbiCallOk onExit (pl.symAddr "__netf2") ctx (fsCmpLeSpec 48) .sysv)
    (hFabsl : AbiCallOk onExit (pl.symAddr "fabsl") ctx (fsFabslSpec 32) .sysv)
    (hGetf2 : AbiCallOk onExit (pl.symAddr "__getf2") ctx (fsCmpGeSpec 48) .sysv)
    (hEqtf2 : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fsCmpLeSpec 48) .sysv)
    (hScalbnl : AbiCallOk onExit (pl.symAddr "scalbnl") ctx (fsScalbnlSpec scalbnlStack) .sysv)
    (hScanexpStack : scanexpStack ≤ Nat.max 320 (Nat.max hexfloatStack (Nat.max fmodlStack scalbnlStack)) := by omega)
    (hMatch : matchesFloatscan floatscanAtom hexfloatId scanexpId rodata = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__floatscan") ctx
      (floatscanSpec fPtr bufPtr tp bs pos shcnt oldErrno
        (floatscanStackNeed hexfloatStack fmodlStack scalbnlStack) dq) .sysv := by
  rw [hsym]
  exact floatscan_of_callees_codeAtom_ok floatscanAtom hexfloatId scanexpId rodata
    hcode hrodata hven fPtr bufPtr tp bs pos shcnt oldErrno
    hexfloatStack scanexpStack fmodlStack scalbnlStack
    hHexfloat hFloatsitf hExtendsftf2 hErrno hShlim hScanexp hFloatunsitf hMul hExtenddftf2
    hDiv hAdd hScalbn hCopysignl hFmodl hSub hNetf2 hFabsl hGetf2 hEqtf2 hScalbnl
    hScanexpStack hMatch

end

end VerifiedLibraries.Musl.Floatscan
