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
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.FloatscanStrtoxV4
import VerifiedLibraries.Musl.Generated.FloatscanStrtodV4
import VerifiedLibraries.Musl.Generated.FloatscanStrtoldV4

/-!
# Verified Musl `strtox`, `strtod`, & `strtold` (`VerifiedLibraries.Musl.Proofs.Floatscan.Strtod`)

Parametric ProofLib V5 (`MidProg`) machine-code verifications of stock musl 1.2.5:
- `strtox` (`strtoxCanonAtom`, `31` insns, `288` B frame, calls `__shlim` and `__floatscan`)
- `strtod` (`strtodCanonAtom`, `7` insns, `16` B frame, calls `strtox` and `__trunctfdf2`)
- `strtold` (`strtoldCanonAtom`, `2` insns, `0` B frame, tail-calls `strtox`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.FloatscanStrtoxV4
open VerifiedLibraries.Musl.Generated.FloatscanStrtodV4
open VerifiedLibraries.Musl.Generated.FloatscanStrtoldV4

/-! ## Shared Private Helpers -/

private theorem veneers_of_remap {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hId : idMap canon.id = atom.id) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
  change pl.veneerAt (idMap canon.id) off = none
  rw [hId]; exact hven off

private theorem endptr_calc (a c : BitVec 64) (didReset : Bool) :
    (a + (if didReset = true then a - (a + c) else 0#64)) + ((a + c) - a) =
      a + (if didReset = true then 0#64 else c) := by
  cases didReset <;> simp only [↓reduceIte, Bool.false_eq_true] <;> bv_omega

private def strtoPre (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) (s p : BitVec 64) : SepProp :=
  ⌜s = sPtr ∧ p = endPtr ∧ ShStringValid sPtr bs 0⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
  ptsTo sPtr dq bs ∗ optEndPtrPre endPtr

private def strtoPost (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (errnoOut : BitVec 32) (dq : Dfrac) (consumed : Nat) (valEq : Prop) : SepProp :=
  ⌜valEq ∧ consumed < bs.length⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoOut ∗
  ptsTo sPtr dq bs ∗ optEndPtrPost endPtr (sPtr + BitVec.ofNat 64 consumed)

/-! ## 1. `strtox` (`31` insns, `288` B frame) -/

private def strtoxSym : SymId := 2

private def strtoxSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "__shlim"
  | 1 => pl.symAddr "__floatscan"
  | 2 => pl.atomAddr strtoxCanonAtom.id
  | _ => 0#64

private def strtoxStackOf (floatscanStack : Nat) : SymId → Nat
  | 0 => shlimStackNeed
  | 1 => floatscanStack
  | 2 => strtoxStackNeed floatscanStack
  | _ => 0

private def strtoxShlimV4Spec (fPtr sPtr : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre
    | [.int .w64 f, .int .w64 _] => ⌜f = fPtr⌝ ∗ shFilePreShlim fPtr sPtr 0xffffffffffffffff#64 sPtr
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 lim], [] =>
      let shend' := if lim ≠ 0#64 ∧ BitVec.slt lim (0xffffffffffffffff#64 - sPtr) then sPtr + lim
        else 0xffffffffffffffff#64
      shFileMem fPtr sPtr 0xffffffffffffffff#64 sPtr shend' lim (sPtr - sPtr)
    | _, _ => ⌜False⌝

private def strtoxFloatscanV4Spec (fPtr sPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 f, .int .w64 _, .int .w64 _] =>
      ⌜f = fPtr ∧ ShStringValid sPtr bs 0⌝ ∗ tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
      shFileMem fPtr (sPtr + BitVec.ofNat 64 0) 0xffffffffffffffff#64 sPtr
        0xffffffffffffffff#64 0#64 0#64 ∗ ptsTo sPtr dq bs
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 prec64, .int .w64 pok64], [.v128 retVal] =>
      let res := floatscanPure muslF128Ops (bs.drop 0) (prec64.truncate 32) (pok64.truncate 32)
      let rpos' := sPtr + BitVec.ofNat 64 (0 + res.consumed)
      let shcnt' := if res.didResetShlim then sPtr - rpos' else 0#64
      ⌜retVal = res.retVal ∧ 0 + res.consumed < bs.length⌝ ∗ tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full (res.errnoOpt.getD oldErrno) ∗
      shFileMem fPtr rpos' 0xffffffffffffffff#64 sPtr 0xffffffffffffffff#64 0#64 shcnt' ∗
      ptsTo sPtr dq bs
    | _, _ => ⌜False⌝

private def strtoxV4Spec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre
    | [.int .w64 s, .int .w64 p, .int .w64 _] => strtoPre sPtr endPtr tp bs oldErrno dq s p
    | _ => ⌜False⌝
  post
    | [.int .w64 _, .int .w64 _, .int .w64 prec64], [.v128 retVal] =>
      let res := strtoxPure muslF128Ops bs (prec64.truncate 32) oldErrno
      strtoPost sPtr endPtr tp bs res.errnoOut dq res.consumed (retVal = res.retVal)
    | _, _ => ⌜False⌝

private def strtoxExt (pl : LinkPlacement) (sPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (strtoxSymAddr pl) strtox_ccTable).withCallFam 0 1
      (fun fPtr => strtoxShlimV4Spec fPtr sPtr)).withCallFam 1 2
    (fun fPtr => strtoxFloatscanV4Spec fPtr sPtr tp bs oldErrno dq)

private def strtoxProg : MidProg :=
  MidProg.add MidProg.empty strtoxSym { fn := strtox_l2, cc := 0 }

private theorem strtox_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32) (dq : Dfrac)
    (args : List Val) :
    (strtoxV4Spec sPtr endPtr tp bs oldErrno dq).pre args ⊢
      wpProgCall arm64V4Arch .erased strtoxProg (strtoxExt pl sPtr tp bs oldErrno dq)
        { tlsBase := 0#64 } (fun o _ => onExit o) strtoxSym 0 args
        ((strtoxV4Spec sPtr endPtr tp bs oldErrno dq).post args) := by
  match args with
  | [.int .w64 s, .int .w64 p, .int .w64 prec64] =>
    dsimp only [strtoxV4Spec, strtoPre]
    ipm enter as [pure hPre, hTp, hErrno, hStr, hEnd]
    rcases hPre with ⟨rfl, rfl, hValid⟩
    ipm exit
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [16, 8, 8, 64, 8, 88, 8, 8, 8, 24]
    prog_steps
    have hShlimCall : (strtoxExt pl s tp bs oldErrno dq).calls 0 1 (strtoxShlimV4Spec (ab 0 + 8#64) s) :=
      Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ (ab 0 + 8#64))
    have hFloatscanCall : (strtoxExt pl s tp bs oldErrno dq).calls 1 2
        (strtoxFloatscanV4Spec (ab 0 + 8#64) s tp bs oldErrno dq) :=
      Arm64EnvCtx.withCallFam_self _ 1 2 _ (ab 0 + 8#64)
    have ha08 : (ab 0 + 8#64) + 0x08#64 = ab 0 + 16#64 := by bv_omega
    have ha10 : (ab 0 + 8#64) + 0x10#64 = ab 0 + 24#64 := by bv_omega
    have ha58 : (ab 0 + 8#64) + 0x58#64 = ab 0 + 96#64 := by bv_omega
    have hab8 : (ab 0 + 8#64) + 0xb8#64 = ab 0 + 192#64 := by bv_omega
    have hac0 : (ab 0 + 8#64) + 0xc0#64 = ab 0 + 200#64 := by bv_omega
    have hac8 : (ab 0 + 8#64) + 0xc8#64 = ab 0 + 208#64 := by bv_omega
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch)
      (spec := strtoxShlimV4Spec (ab 0 + 8#64) s)
      (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
        ptsTo s dq bs ∗ optEndPtrPre p ∗ ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 32#64) 64 ∗
        ptsToUninit (ab 0 + 104#64) 88 ∗ ptsToUninit (ab 0 + 216#64) 24)
      rfl hShlimCall ?_ ?_
    · dsimp only [strtoxShlimV4Spec, shFilePreShlim, ptsToU64, Val.encodeLE, Val.as64,
        envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      rw [ha08, ha10, ha58, hab8, hac0, hac8]
      refine Entails.trans ?_ (bupd_intro _)
      have hPure : (emp : SepProp) ⊢ ⌜ab 0 + 8#64 = ab 0 + 8#64⌝ := pure_intro rfl
      refine Entails.trans ?_ (sepConj_mono (sepConj_mono hPure (Entails.refl _)) (Entails.refl _))
      sep_perm
    · intro retsShlim
      match retsShlim with
      | [] =>
        dsimp only [strtoxShlimV4Spec, shFileMem, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hShendZ :
            (if (0#64 : BitVec 64) ≠ 0#64 ∧ BitVec.slt 0#64 (0xffffffffffffffff#64 - s) then s + 0#64
             else 0xffffffffffffffff#64) = 0xffffffffffffffff#64 := by simp
        rw [hShendZ, BitVec.sub_self s]
        prog_steps
        refine wpProgOps_call_ext_bupd (A := arm64V4Arch)
          (spec := strtoxFloatscanV4Spec (ab 0 + 8#64) s tp bs oldErrno dq)
          (F := optEndPtrPre p ∗ ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗
            ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 32#64) 64 ∗
            ptsToUninit (ab 0 + 104#64) 88 ∗ ptsToUninit (ab 0 + 216#64) 24)
          rfl hFloatscanCall ?_ ?_
        · dsimp only [strtoxFloatscanV4Spec, shFileMem, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.reverse_nil, List.nil_append, evalCorePureOp, Val.as64]
          rw [BitVec.add_zero s]
          refine Entails.trans ?_ (bupd_intro _)
          have hPure : (emp : SepProp) ⊢ ⌜ab 0 + 8#64 = ab 0 + 8#64 ∧ ShStringValid s bs 0⌝ :=
            pure_intro ⟨rfl, hValid⟩
          refine Entails.trans ?_
            (sepConj_mono (sepConj_mono hPure (Entails.refl _)) (Entails.refl _))
          sep_perm
        · intro rets
          match rets with
          | [.v128 retVal] =>
            dsimp only [strtoxFloatscanV4Spec, shFileMem, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              List.reverse_nil, List.nil_append, evalCorePureOp, Val.as64]
            have hPrecEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 prec64)) =
                BitVec.truncate 32 prec64 := by bv_omega
            have hPok : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
            rw [ha08, ha10, ha58, hab8, hac0, hac8, hPrecEq, hPok, List.drop_zero, Nat.zero_add]
            ipm enter as [[pure hRet, hTp', hErrno', [hRpos, hRend, hBuf, hShend, hShlim, hShcnt], hStr'], hFrame]
            ipm exit
            have hConsLt :
                (if (floatscanPure muslF128Ops bs (prec64.truncate 32) 1#32).didResetShlim
                 then 0 else (floatscanPure muslF128Ops bs (prec64.truncate 32) 1#32).consumed) < bs.length := by
              split; · exact hValid.2.1
              · exact hRet.2
            prog_steps
            by_cases hp : p = 0#64
            · subst hp
              simp only [beq_self_eq_true, ↓reduceIte]
              prog_steps
              prog_reclaim
              dsimp only [strtoxV4Spec, strtoPost, strtoxPure, optEndPtrPre, optEndPtrPost]
              simp only [↓reduceIte]
              generalize floatscanPure muslF128Ops bs (prec64.truncate 32) 1#32 = fsRes at hRet hConsLt ⊢
              ipm enter; ipm goal split; · ipm goal pure; exact ⟨hRet.1, hConsLt⟩
              · ipm frame!
            · have hpB : (p == 0#64) = false := beq_false_of_ne hp
              rw [hpB]; simp only [Bool.false_eq_true, ↓reduceIte, optEndPtrPre, hp]
              prog_steps
              prog_reclaim
              dsimp only [strtoxV4Spec, strtoPost, strtoxPure, optEndPtrPost, Val.encodeLE, Val.as64, ptsToU64]
              simp only [hp, ↓reduceIte]
              generalize floatscanPure muslF128Ops bs (prec64.truncate 32) 1#32 = fsRes at hRet hConsLt ⊢
              have hEndVal :
                  s + (if fsRes.didResetShlim = true then s - (s + BitVec.ofNat 64 fsRes.consumed) else 0#64) +
                      (s + BitVec.ofNat 64 fsRes.consumed - s) =
                  s + BitVec.ofNat 64 (if fsRes.didResetShlim = true then 0 else fsRes.consumed) := by
                simpa only [apply_ite (BitVec.ofNat 64)] using
                  endptr_calc s (BitVec.ofNat 64 fsRes.consumed) fsRes.didResetShlim
              rw [hEndVal]
              ipm enter; ipm goal split; · ipm goal pure; exact ⟨hRet.1, hConsLt⟩
              · ipm frame!
          | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
            simp only [strtoxFloatscanV4Spec]; exact pure_sepConj_elim_left False.elim
      | _ :: _ =>
        simp only [strtoxShlimV4Spec]; exact pure_sepConj_elim_left False.elim
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _
  | .v128 _ :: _ | .bool _ :: _ | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w16 _ :: _ | .int .w64 _ :: .int .w32 _ :: _
  | .int .w64 _ :: .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w64 _ :: .int .w16 _ :: _
  | .int .w64 _ :: .int .w64 _ :: .int .w32 _ :: _ =>
    simp only [strtoxV4Spec]; exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 verification of `strtox` over any matching `CodeAtom` and caller-supplied
    `__shlim` and `__floatscan` `AbiCallOk` contracts. -/
theorem strtox_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (floatscanStack : Nat)
    (hShlim : ∀ fPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__shlim") ctx (shlimSpec fPtr sPtr 0xffffffffffffffff#64 sPtr))
    {dq : Dfrac}
    (hFloatscan : ∀ fPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__floatscan") ctx
        (floatscanSpec fPtr sPtr tp bs 0 0#64 oldErrno floatscanStack dq))
    (hMatch : matchesStrtox atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno (strtoxStackNeed floatscanStack) dq) .sysv := by
  let idMap := strtoxIdMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hIdCode : idMap strtoxCanonAtom.id = atom.id := by
    change idMap strtoxCanonId = atom.id; simp [idMap, strtoxIdMap]
  have hCode' : ctx ⊢ CodeAtomLoaded strtoxCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strtoxCanonAtom pl' := veneers_of_remap hIdCode hven
  have hExtSound : Arm64ExtSound onExit ctx (strtoxExt pl' sPtr tp bs oldErrno dq)
      (strtoxStackOf floatscanStack) .sysv :=
    arm64ExtSound_withCallFam
      (arm64ExtSound_withCallFam
        (arm64ExtSound_empty (strtoxSymAddr pl') strtox_ccTable (strtoxStackOf floatscanStack))
        (cc := aapcs64CallConv 2 0 0 0 false)
        (sig := { argLocs := [.x 0, .x 1], retLocs := [], stackNeed := shlimStackNeed, flavor := .sysv })
        rfl rfl fun fPtr => abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 2 0 0 0 false)
          (stackNeed := shlimStackNeed) (v4Spec := strtoxShlimV4Spec fPtr sPtr)
          rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hShlim fPtr))
      (cc := aapcs64CallConv 3 0 0 1 false)
      (sig := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.v 0], stackNeed := floatscanStack, flavor := .sysv })
      rfl rfl fun fPtr => abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 1 false)
        (stackNeed := floatscanStack) (v4Spec := strtoxFloatscanV4Spec fPtr sPtr tp bs oldErrno dq)
        rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hFloatscan fPtr)
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := strtoxExt pl' sPtr tp bs oldErrno dq) (stackOf := strtoxStackOf floatscanStack)
    (sym := strtoxSym) (ccId := 0) (fn := strtox_l2)
    (spec := strtoxV4Spec sPtr endPtr tp bs oldErrno dq) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := strtox_lowerSoundWith onExit pl' ctx envCtx floatscanStack
        (fun d => strtoxStackOf floatscanStack d.sym) hCode' hVen'
        (fun d hd => by
          simp only [strtox_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl; · exact Nat.zero_le _
          · exact Nat.le_refl _)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          simp only [strtox_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, ?_⟩
            have hAddr : (strtoxExt pl' sPtr tp bs oldErrno dq).symAddr 0 =
                pl'.resolveTarget (.sym "__shlim" false) 0 := by
              change pl.symAddr "__shlim" = pl.symAddr "__shlim" + 0#64; bv_omega
            rw [← hAddr]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            have hAddr : (strtoxExt pl' sPtr tp bs oldErrno dq).symAddr 1 =
                pl'.resolveTarget (.sym "__floatscan" false) 0 := by
              change pl.symAddr "__floatscan" = pl.symAddr "__floatscan" + 0#64; bv_omega
            rw [← hAddr]; exact hCalls 1 2 calleeCc sig spec hLk hSig hCall)
      exact hL.forget)
    (strtox_wp onExit pl' sPtr endPtr tp bs oldErrno dq)
  have hAddr : pl'.atomAddr strtoxCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap strtoxCanonAtom.id) = pl.atomAddr atom.id; rw [hIdCode]
  change AbiCallOk onExit (pl'.atomAddr strtoxCanonAtom.id) ctx _ .sysv at hRaw
  rw [hAddr] at hRaw
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Symbol-addressed wrapper for `strtox_of_callees_codeAtom_ok`. -/
theorem strtox_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (hsym : pl.symAddr "strtox" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (floatscanStack : Nat)
    (hShlim : ∀ fPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__shlim") ctx (shlimSpec fPtr sPtr 0xffffffffffffffff#64 sPtr))
    {dq : Dfrac}
    (hFloatscan : ∀ fPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__floatscan") ctx
        (floatscanSpec fPtr sPtr tp bs 0 0#64 oldErrno floatscanStack dq))
    (hMatch : matchesStrtox atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtox") ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno (strtoxStackNeed floatscanStack) dq) .sysv := by
  rw [hsym]
  exact strtox_of_callees_codeAtom_ok atom hcode hven sPtr endPtr tp bs oldErrno
    floatscanStack hShlim hFloatscan hMatch

end

/-! ## 2. `strtod` (`7` insns, `16` B frame) -/

private def strtodSym : SymId := 2

private def strtodSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr strtoxCanonId
  | 1 => pl.symAddr "__trunctfdf2"
  | 2 => pl.atomAddr strtodCanonAtom.id
  | _ => 0#64

private def strtodStackOf (strtoxStack : Nat) : SymId → Nat
  | 0 => strtoxStack
  | 1 => 32
  | 2 => strtodStackNeed strtoxStack
  | _ => 0

private def strtodTrunctfV4Spec : V4CallSpec SepProp where
  cc := 2
  pre | [.v128 _] => emp | _ => ⌜False⌝
  post | [.v128 a], [.v128 r] => ⌜r.truncate 64 = f128ToF64 a⌝ | _, _ => ⌜False⌝

private def strtodV4Spec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre | [.int .w64 s, .int .w64 p] => strtoPre sPtr endPtr tp bs oldErrno dq s p | _ => ⌜False⌝
  post
    | _, [.v128 retVal] =>
      let res := strtodPure muslF128Ops bs oldErrno
      strtoPost sPtr endPtr tp bs res.errnoOut dq res.consumed (retVal.truncate 64 = res.retVal)
    | _, _ => ⌜False⌝

private def strtodExt (pl : LinkPlacement) (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (strtodSymAddr pl) strtod_ccTable).withCall 0 1
      { strtoxV4Spec sPtr endPtr tp bs oldErrno dq with cc := 1 }).withCall 1 2 strtodTrunctfV4Spec

private def strtodProg : MidProg :=
  MidProg.add MidProg.empty strtodSym { fn := strtod_l2, cc := 0 }

private theorem strtod_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32) (dq : Dfrac)
    (args : List Val) :
    (strtodV4Spec sPtr endPtr tp bs oldErrno dq).pre args ⊢
      wpProgCall arm64V4Arch .erased strtodProg (strtodExt pl sPtr endPtr tp bs oldErrno dq)
        { tlsBase := 0#64 } (fun o _ => onExit o) strtodSym 0 args
        ((strtodV4Spec sPtr endPtr tp bs oldErrno dq).post args) := by
  match args with
  | [.int .w64 s, .int .w64 p] =>
    dsimp only [strtodV4Spec, strtoPre]
    ipm enter as [pure hPre, hTp, hErrno, hStr, hEnd]
    rcases hPre with ⟨rfl, rfl, hValid⟩
    ipm exit
    prog_inline; intro ab _; prog_steps
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch)
      (spec := { strtoxV4Spec s p tp bs oldErrno dq with cc := 1 }) (F := emp)
      rfl (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self _ 0 1 _)) ?_ ?_
    · dsimp only [strtoxV4Spec, strtoPre, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans ?_ (bupd_intro _)
      ipm enter; ipm goal split
      · ipm goal split; · ipm goal pure; exact ⟨rfl, rfl, hValid⟩
        · ipm frame!
      · ipm frame!
    · intro rets1
      match rets1 with
      | [.v128 x128] =>
        dsimp only [strtoxV4Spec, strtoPost, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        ipm enter as [[pure hX, hTp', hErrno', hStr', hEnd'], hAlloca]
        ipm exit
        refine wpProgOps_call_ext_bupd (A := arm64V4Arch)
          (spec := strtodTrunctfV4Spec)
          (F := tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full (strtoxPure muslF128Ops bs ((1#64 : BitVec 64).truncate 32) oldErrno).errnoOut ∗
            ptsTo s dq bs ∗
            optEndPtrPost p (s + BitVec.ofNat 64 (strtoxPure muslF128Ops bs ((1#64 : BitVec 64).truncate 32) oldErrno).consumed))
          rfl (Arm64EnvCtx.withCall_self _ 1 2 _) ?_ ?_
        · simp only [strtodTrunctfV4Spec, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, Option.getD_some,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine Entails.trans ?_ (bupd_intro _); ipm enter; ipm frame!
        · intro rets2
          match rets2 with
          | [.v128 r64] =>
            simp only [strtodTrunctfV4Spec, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_zero, Option.getD_some,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            ipm enter as [pure hTrunc, hFrame]; ipm exit
            prog_steps
            dsimp only [strtodV4Spec, strtoPost, strtodPure]
            have hPrec : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
            rw [hPrec] at hX ⊢; rw [hX.1] at hTrunc
            ipm enter; ipm goal split; · ipm goal pure; exact ⟨hTrunc, hX.2⟩
            · ipm frame!
          | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
            simp only [strtodTrunctfV4Spec]; exact pure_sepConj_elim_left False.elim
      | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
        simp only [strtoxV4Spec]; exact pure_sepConj_elim_left False.elim
  | [] | [_] | _ :: _ :: _ :: _ | .v128 _ :: _ | .bool _ :: _
  | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w16 _ :: _ | .int .w64 _ :: .int .w32 _ :: _ =>
    simp only [strtodV4Spec]; exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 verification of `strtod` over any matching `CodeAtom` and caller-supplied
    `strtox` and `__trunctfdf2` `AbiCallOk` contracts. -/
theorem strtod_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (strtoxId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (strtoxStack : Nat) {dq : Dfrac}
    (hStrtox : AbiCallOk onExit (pl.atomAddr strtoxId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq))
    (hTrunctf : AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctx fsTrunctfdf2Spec)
    (hMatch : matchesStrtod atom strtoxId = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtodSpec sPtr endPtr tp bs oldErrno (strtodStackNeed strtoxStack) dq) .sysv := by
  let idMap := strtodIdMap atom.id strtoxId
  let pl' := remapAtomPlacement idMap pl
  have hIdCode : idMap strtodCanonAtom.id = atom.id := by
    change idMap strtodCanonId = atom.id; simp [idMap, strtodIdMap]
  have hIdStrtox : idMap strtoxCanonId = strtoxId := by
    have hNe : (strtoxCanonId == strtodCanonId) = false := by decide
    simp [idMap, strtodIdMap, hNe]
  have hCode' : ctx ⊢ CodeAtomLoaded strtodCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strtodCanonAtom pl' := veneers_of_remap hIdCode hven
  have hStrtox' : AbiCallOk onExit (pl'.atomAddr strtoxCanonId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq) := by
    change AbiCallOk onExit (pl.atomAddr (idMap strtoxCanonId)) ctx _; rw [hIdStrtox]; exact hStrtox
  have hExtSound : Arm64ExtSound onExit ctx (strtodExt pl' sPtr endPtr tp bs oldErrno dq)
      (strtodStackOf strtoxStack) .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_withCall
        (arm64ExtSound_empty (strtodSymAddr pl') strtod_ccTable (strtodStackOf strtoxStack))
        (cc := aapcs64CallConv 3 0 0 1 false)
        (sig := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.v 0], stackNeed := strtoxStack, flavor := .sysv })
        rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 1 false) (stackNeed := strtoxStack)
          (v4Spec := { strtoxV4Spec sPtr endPtr tp bs oldErrno dq with cc := 1 })
          rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hStrtox'))
      (cc := aapcs64CallConv 0 0 1 1 false)
      (sig := { argLocs := [.v 0], retLocs := [.v 0], stackNeed := 32, flavor := .sysv })
      rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 1 1 false) (stackNeed := 32)
        (v4Spec := strtodTrunctfV4Spec) rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hTrunctf)
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := strtodExt pl' sPtr endPtr tp bs oldErrno dq) (stackOf := strtodStackOf strtoxStack)
    (sym := strtodSym) (ccId := 0) (fn := strtod_l2)
    (spec := strtodV4Spec sPtr endPtr tp bs oldErrno dq) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := strtod_lowerSoundWith onExit pl' ctx envCtx (Nat.max strtoxStack 32)
        (fun d => strtodStackOf strtoxStack d.sym) hCode' hVen'
        (fun d hd => by
          simp only [strtod_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl; · exact Nat.le_max_left strtoxStack 32
          · exact Nat.le_max_right strtoxStack 32)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          simp only [strtod_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, ?_⟩
            have hAddr : (strtodExt pl' sPtr endPtr tp bs oldErrno dq).symAddr 0 =
                pl'.resolveTarget (.atom strtoxCanonId 0) 0 := by
              dsimp only [strtodExt, strtodSymAddr, Arm64EnvCtx.withCall_symAddr,
                Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; bv_omega
            rw [← hAddr]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            have hAddr : (strtodExt pl' sPtr endPtr tp bs oldErrno dq).symAddr 1 =
                pl'.resolveTarget (.sym "__trunctfdf2" false) 0 := by
              change pl.symAddr "__trunctfdf2" = pl.symAddr "__trunctfdf2" + 0#64; bv_omega
            rw [← hAddr]; exact hCalls 1 2 calleeCc sig spec hLk hSig hCall)
      exact hL.forget)
    (strtod_wp onExit pl' sPtr endPtr tp bs oldErrno dq)
  have hAddr : pl'.atomAddr strtodCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap strtodCanonAtom.id) = pl.atomAddr atom.id; rw [hIdCode]
  change AbiCallOk onExit (pl'.atomAddr strtodCanonAtom.id) ctx _ .sysv at hRaw
  rw [hAddr] at hRaw
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Symbol-addressed wrapper for `strtod_of_callees_codeAtom_ok`. -/
theorem strtod_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (strtoxId : AtomId)
    (hsym : pl.symAddr "strtod" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (strtoxStack : Nat) {dq : Dfrac}
    (hStrtox : AbiCallOk onExit (pl.atomAddr strtoxId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq))
    (hTrunctf : AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctx fsTrunctfdf2Spec)
    (hMatch : matchesStrtod atom strtoxId = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtod") ctx
      (strtodSpec sPtr endPtr tp bs oldErrno (strtodStackNeed strtoxStack) dq) .sysv := by
  rw [hsym]
  exact strtod_of_callees_codeAtom_ok atom strtoxId hcode hven sPtr endPtr tp bs oldErrno
    strtoxStack hStrtox hTrunctf hMatch

end

/-! ## 3. `strtold` (`2` insns, `0` B frame, tail-call to `strtox`) -/

private def strtoldSym : SymId := 1

private def strtoldSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr strtoxCanonId
  | 1 => pl.atomAddr strtoldCanonAtom.id
  | _ => 0#64

private def strtoldV4Spec (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre | [.int .w64 s, .int .w64 p] => strtoPre sPtr endPtr tp bs oldErrno dq s p | _ => ⌜False⌝
  post
    | _, [.v128 retVal] =>
      let res := strtoldPure muslF128Ops bs oldErrno
      strtoPost sPtr endPtr tp bs res.errnoOut dq res.consumed (retVal = res.retVal)
    | _, _ => ⌜False⌝

private def strtoldExt (pl : LinkPlacement) (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (dq : Dfrac) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (strtoldSymAddr pl) strtold_ccTable).withCall 0 1
    { strtoxV4Spec sPtr endPtr tp bs oldErrno dq with cc := 1 }

private def strtoldProg : MidProg :=
  MidProg.add MidProg.empty strtoldSym { fn := strtold_l2, cc := 0 }

private theorem strtold_wp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32) (dq : Dfrac)
    (args : List Val) :
    (strtoldV4Spec sPtr endPtr tp bs oldErrno dq).pre args ⊢
      wpProgCall arm64V4Arch .erased strtoldProg (strtoldExt pl sPtr endPtr tp bs oldErrno dq)
        { tlsBase := 0#64 } (fun o _ => onExit o) strtoldSym 0 args
        ((strtoldV4Spec sPtr endPtr tp bs oldErrno dq).post args) := by
  match args with
  | [.int .w64 s, .int .w64 p] =>
    prog_inline; intro ab _; prog_steps
    refine arm64WpProgTerm_tailCall_ext (F := emp)
      (spec := { strtoxV4Spec sPtr endPtr tp bs oldErrno dq with cc := 1 })
      rfl (Or.inl ⟨rfl, rfl, rfl⟩)
      (by dsimp only [strtoldV4Spec, strtoxV4Spec, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; sep_perm) ?_
    intro rets
    match rets with
    | [.v128 retVal] =>
      dsimp only [strtoxV4Spec, strtoldV4Spec, strtoldPure, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hPrec : (2#64 : BitVec 64).truncate 32 = 2#32 := rfl
      rw [hPrec]; sep_perm
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      simp only [strtoxV4Spec, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact pure_sepConj_elim_left False.elim
  | [] | [_] | _ :: _ :: _ :: _ | .v128 _ :: _ | .bool _ :: _
  | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
  | .int .w64 _ :: .v128 _ :: _ | .int .w64 _ :: .bool _ :: _
  | .int .w64 _ :: .int .w8 _ :: _ | .int .w64 _ :: .int .w16 _ :: _ | .int .w64 _ :: .int .w32 _ :: _ =>
    simp only [strtoldV4Spec]; exact pure_elim False.elim

public section

/-- Parametric ProofLib V5 verification of `strtold` (tail-calling `strtox`) over any matching
    `CodeAtom` and caller-supplied `strtox` `AbiCallOk` contract. -/
theorem strtold_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (strtoxId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (strtoxStack : Nat) {dq : Dfrac}
    (hStrtox : AbiCallOk onExit (pl.atomAddr strtoxId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq))
    (hMatch : matchesStrtold atom strtoxId = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strtoldSpec sPtr endPtr tp bs oldErrno (strtoldStackNeed strtoxStack) dq) .sysv := by
  let idMap := strtoldIdMap atom.id strtoxId
  let pl' := remapAtomPlacement idMap pl
  have hIdCode : idMap strtoldCanonAtom.id = atom.id := by
    change idMap strtoldCanonId = atom.id; simp [idMap, strtoldIdMap]
  have hIdStrtox : idMap strtoxCanonId = strtoxId := by
    have hNe : (strtoxCanonId == strtoldCanonId) = false := by decide
    simp [idMap, strtoldIdMap, hNe]
  have hCode' : ctx ⊢ CodeAtomLoaded strtoldCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strtoldCanonAtom pl' := veneers_of_remap hIdCode hven
  have hStrtox' : AbiCallOk onExit (pl'.atomAddr strtoxCanonId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq) := by
    change AbiCallOk onExit (pl.atomAddr (idMap strtoxCanonId)) ctx _; rw [hIdStrtox]; exact hStrtox
  have hExtSound : Arm64ExtSound onExit ctx (strtoldExt pl' sPtr endPtr tp bs oldErrno dq)
      (fun _ => strtoxStack) .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_empty (strtoldSymAddr pl') strtold_ccTable (fun _ => strtoxStack))
      (cc := aapcs64CallConv 3 0 0 1 false)
      (sig := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.v 0], stackNeed := strtoxStack, flavor := .sysv })
      rfl rfl (abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 3 0 0 1 false) (stackNeed := strtoxStack)
        (v4Spec := { strtoxV4Spec sPtr endPtr tp bs oldErrno dq with cc := 1 })
        rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hStrtox')
  have hRaw := abiCallOk_of_singleMidFn_noTpidr
    (ext := strtoldExt pl' sPtr endPtr tp bs oldErrno dq) (stackOf := fun _ => strtoxStack)
    (sym := strtoldSym) (ccId := 0) (fn := strtold_l2)
    (spec := strtoldV4Spec sPtr endPtr tp bs oldErrno dq) (flavor := .sysv)
    hExtSound rfl rfl
    (fun envCtx _ _ _ hCalls => by
      have hL := strtold_lowerSoundWith onExit pl' ctx envCtx strtoxStack (fun _ => strtoxStack)
        hCode' hVen' (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          simp only [strtold_hints, List.mem_singleton] at hd; subst hd
          refine ⟨rfl, ?_⟩
          have hAddr : (strtoldExt pl' sPtr endPtr tp bs oldErrno dq).symAddr 0 =
              pl'.resolveTarget (.atom strtoxCanonId 0) 0 := by
            dsimp only [strtoldExt, strtoldSymAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; bv_omega
          rw [← hAddr]; exact hCalls 0 1 calleeCc sig spec hLk hSig hCall)
      have hF : Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr strtoldCanonAtom.id) ctx envCtx
          strtold_cc strtoxStack .sysv strtold_l2 := by
        simpa [strtold_hints, Nat.zero_add] using hL.forget
      exact hF)
    (strtold_wp onExit pl' sPtr endPtr tp bs oldErrno dq)
  have hAddr : pl'.atomAddr strtoldCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap strtoldCanonAtom.id) = pl.atomAddr atom.id; rw [hIdCode]
  change AbiCallOk onExit (pl'.atomAddr strtoldCanonAtom.id) ctx _ .sysv at hRaw
  rw [hAddr] at hRaw
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRaw

/-- Symbol-addressed wrapper for `strtold_of_callees_codeAtom_ok`. -/
theorem strtold_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (strtoxId : AtomId)
    (hsym : pl.symAddr "strtold" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sPtr endPtr tp : BitVec 64) (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (strtoxStack : Nat) {dq : Dfrac}
    (hStrtox : AbiCallOk onExit (pl.atomAddr strtoxId) ctx
      (strtoxSpec sPtr endPtr tp bs oldErrno strtoxStack dq))
    (hMatch : matchesStrtold atom strtoxId = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strtold") ctx
      (strtoldSpec sPtr endPtr tp bs oldErrno (strtoldStackNeed strtoxStack) dq) .sysv := by
  rw [hsym]
  exact strtold_of_callees_codeAtom_ok atom strtoxId hcode hven sPtr endPtr tp bs oldErrno
    strtoxStack hStrtox hMatch

end

end VerifiedLibraries.Musl.Floatscan
