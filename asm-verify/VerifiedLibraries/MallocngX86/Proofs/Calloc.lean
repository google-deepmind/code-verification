/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.Deps

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Generated.X86.CallocCert

/-!
# ProofLib V5 Proof of `calloc` (`VerifiedLibraries.MallocngX86.Proofs.Calloc`)

Verifies `callocAtom` over arbitrary `pl : LinkPlacement` from `callocCert` (`ProofLib.X86.Program`
Tier 0 `MidProg`), covering:
1. `memsetFlexZeroFnSpec`: `memset(dst, 0, len)` over partially-scanned buffers
   (`ptsToUninit dst k ∗ ptsTo (dst + k) .full bs`, `k + bs.length = len`), derived directly from
   `memsetUninitFnSpec`;
2. Full-range `calloc(nmemb, size)` (`1 ≤ nmemb * size ≤ maxReq`, no 64-bit overflow):
   - Fast return when `__malloc_replaced = 0` and `__malloc_allzerop(ptr) ≠ 0`;
   - Small fast path (`total ≤ 4095`): direct tail-call to `memset(ptr, 0, total)`;
   - Large multi-page `mal0_clear` loop (`4096 ≤ total`): tail-page `memset`, backwards 16-byte
     zero scan (`wpOp_load_uninit_erased_intro`), selective dirty-page `memset`, and final head
     tail-call `memset`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.CallocCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

private theorem bv_append_eq_zero {n m : Nat} {a : BitVec n} {b : BitVec m}
    (h : a ++ b = 0#(n + m)) : a = 0#n ∧ b = 0#m := by
  constructor
  · ext i hi
    have := congrArg (fun x : BitVec (n + m) => x[m + i]'(by omega)) h
    simpa [BitVec.getElem_append, show ¬(m + i < m) by omega] using this
  · ext i hi
    have := congrArg (fun x : BitVec (n + m) => x[i]'(by omega)) h
    simpa [BitVec.getElem_append, hi] using this

private theorem leBytes8_zero_of_decode_zero {bs : List (BitVec 8)} (hlen : bs.length = 8)
    (hdec : AsmCore.word64OfBytesLE bs 0 = 0#64) : bs = List.replicate 8 0#8 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hdec
  rcases bv_append_eq_zero hdec with ⟨hHi, hLo⟩
  rcases bv_append_eq_zero hHi with ⟨h765, hb4⟩
  rcases bv_append_eq_zero h765 with ⟨h76, hb5⟩
  rcases bv_append_eq_zero h76 with ⟨hb7, hb6⟩
  rcases bv_append_eq_zero hLo with ⟨h321, hb0⟩
  rcases bv_append_eq_zero h321 with ⟨h32, hb1⟩
  rcases bv_append_eq_zero h32 with ⟨hb3, hb2⟩
  subst hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  rfl

local dsimproc reduceResolveAlias (L2.Fact.resolveAlias _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local dsimproc reduceResolveAliasAux (L2.Fact.resolveAliasAux _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [reduceResolveAlias, reduceResolveAliasAux,
    List.reverse, List.reverseAux, List.map,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

private theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ptsTo_replicate_append (a : BitVec 64) (m n : Nat) (c : BitVec 8)
    (hbound : m + n ≤ 2 ^ 64) :
    (X86.ptsTo a .full (List.replicate m c) ∗
      X86.ptsTo (a + BitVec.ofNat 64 m) .full (List.replicate n c)) =
    X86.ptsTo a .full (List.replicate (m + n) c) := by
  rw [list_replicate_add, X86.ptsTo_append (by simp; exact hbound), List.length_replicate]

public section

/-- Flexible `memset(dst, 0, len)` contract accepting any split of `[dst, dst + len)` into an
    uninitialized prefix `[dst, dst + k)` and an initialized suffix `[dst + k, dst + len)`. -/
@[expose] def memsetFlexZeroFnSpec (dst : BitVec 64) (k : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 len :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = 0#8 ∧ len.toNat = k + bs.length ∧
           dst.toNat + (k + bs.length) ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst k ∗
          X86.ptsTo (dst + BitVec.ofNat 64 k) .full bs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗
        X86.ptsTo dst .full (List.replicate (k + bs.length) 0#8) }

/-- Derive `memsetFlexZeroFnSpec` directly from `memsetUninitFnSpec` by converting the scanned
    suffix back to `ptsToUninit` via `X86.ptsTo_to_uninit` + `FnSpecAt.bupd_pre`. -/
theorem memset_flex_zero_of_uninit {cfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    (dst : BitVec 64) (k : Nat) (bs : List (BitVec 8)) (sn : Nat := 0)
    (hMs : FnSpecAt cfg addr ctx (memsetUninitFnSpec dst 0#8 (k + bs.length))) :
    FnSpecAt cfg addr ctx (memsetFlexZeroFnSpec dst k bs sn) := by
  have hBupd := FnSpecAt.bupd_pre hMs
  refine FnSpec.weaken (s := { memsetUninitFnSpec dst 0#8 (k + bs.length) with
      spec := { (memsetUninitFnSpec dst 0#8 (k + bs.length)).spec with
        pre := fun args => |==> (memsetUninitFnSpec dst 0#8 (k + bs.length)).spec.pre args } })
    (Nat.zero_le sn) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hBupd
  dsimp only [memsetFlexZeroFnSpec, memsetUninitFnSpec]
  cases args with
  | nil => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
  | cons a0 r0 =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
        | cons a1 r1 =>
          cases a1 with
          | int w1 byte =>
            cases w1 with
            | w64 =>
              cases r1 with
              | nil => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
              | cons a2 r2 =>
                cases a2 with
                | int w2 len =>
                  cases w2 with
                  | w64 =>
                    refine X86.pure_sepConj_elim_left fun ⟨hp, hb, hlen, hbound⟩ => ?_
                    have hSum : k + bs.length ≤ 2 ^ 64 := by omega
                    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit _ _)) ?_
                    refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
                    rw [← X86.ptsToUninit_add hSum]
                    exact X86.pure_sepConj_intro_left ⟨hp, hb, hlen, hbound⟩ X86.Entails.rfl
                  | w8 | w16 | w32 => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
                | _ => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
            | w8 | w16 | w32 => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
          | _ => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
      | w8 | w16 | w32 => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)
    | _ => exact X86.Entails.trans (X86.pure_elim False.elim) (X86.bupd_intro _)

/-- Unified `allzerop` specification: returns `1#64` if `isZero = true`, else `0#64`,
    preserving `R`. -/
@[expose] def allzeropBoolFnSpec (ptr : BitVec 64) (isZero : Bool) (R : X86.SepProp)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ => ⌜p = ptr⌝ ∗ R
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (if isZero then 1#64 else 0#64)]⌝ ∗ R }

/-- Extended `malloc` contract for `calloc` exposing a boolean `isZero` witness:
    when `isZero = true`, the returned buffer is already `List.replicate req 0#8`;
    when `isZero = false`, it is `X86.ptsToUninit ptr req`. -/
@[expose] def mallocCalleeForCallocFnSpec (heap : Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → Bool → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜1 ≤ req ∧
            req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ∃ₛ isZero : Bool,
            ⌜ptr ≠ 0#64 ∧
              ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧
              ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            (if isZero then X86.ptsTo ptr .full (List.replicate req 0#8)
             else X86.ptsToUninit ptr req) ∗
            block ptr req isZero ∗
            heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

private theorem callocCert_stackNeed_eq : callocCert.stackNeed = 32 := by decide

private theorem callocCert_frameSize_eq : callocCert.frameSize = 24 := by decide

private theorem callocCert_base :
    (callocCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) = true := by decide

private theorem callocCert_callees_mem :
    ∀ c ∈ callocCert.callees,
      (c.symId = 1 ∧ c.target = .sym "malloc" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 3 ∧ c.target = .sym "memset" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 4 ∧ c.target = .sym "___errno_location" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 5 ∧ c.target = .sym "__malloc_allzerop" true ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = false) ∨
      (c.symId = 3 ∧ c.target = .sym "memset" false ∧
        c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧ c.isTail = true) := by
  decide

private theorem callocCert_dataRefs_mem :
    ∀ d ∈ callocCert.dataRefs,
      d.symId = 2 ∧ d.target = .sym "__malloc_replaced" false ∧
      d.effAddend = 0 := by
  decide

private theorem pure_sep_left_elim {φ : Prop} {P F Q : X86.SepProp} (h : φ → (P ∗ F) ⊢ Q) :
    ((⌜φ⌝ ∗ P) ∗ F) ⊢ Q := by
  rw [X86.sepConj_assoc]; exact X86.pure_sepConj_elim_left h

private theorem bv64_add_sub_cancel (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (m + n) - BitVec.ofNat 64 n = a + BitVec.ofNat 64 m := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv64_add_sub_left (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 m - a = BitVec.ofNat 64 m := by
  bv_omega

private theorem wpOps_load64_uninit_erased
    {runCfg : X86.RunCfg} {P : MidProg} {env : ProofLib.X86.Program.X86EnvCtx}
    {ab : AllocaId → BitVec 64} {rest : List Op} {vEnv : List Val}
    {k : List Val → X86.SepProp} {addrVar : VarId} {addr : BitVec 64} {Frame : X86.SepProp}
    (hAddr : (envGet vEnv addrVar).as64 = addr)
    (hCont : ∀ bs : List (BitVec 8), bs.length = 8 →
      (X86.ptsTo addr .full bs ∗ Frame) ⊢
        wpOps (progArch x86V4Arch .erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
          .erased env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
          rest (Val.decodeLE .w64 bs :: vEnv) k) :
    (X86.ptsToUninit addr 8 ∗ Frame) ⊢
      wpOps (progArch x86V4Arch .erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        .erased env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
        (Op.load .w64 addrVar :: rest) vEnv k := by
  change _ ⊢ wpOp _ _ _ _ _ _ _ _ _
  refine wpOp_load_uninit_erased_intro
    (progArch x86V4Arch .erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o) .w64 addrVar vEnv _ (R := Frame) ?_ ?_
  · change (X86.ptsToUninit addr 8 ∗ Frame) ⊢ (X86.ptsToUninit (envGet vEnv addrVar).as64 8 ∗ Frame)
    rw [hAddr]; exact X86.Entails.rfl
  · intro bs hbs
    change (X86.ptsTo (envGet vEnv addrVar).as64 .full bs ∗ Frame) ⊢ _
    rw [hAddr]
    exact hCont bs hbs

private theorem calloc_bv64_add_sub_cancel (a b : BitVec 64) : (a + b) - b = a := by
  bv_omega

private theorem calloc_bv64_add_eq_left_zero {a b : BitVec 64} (h : a + b = a) : b = 0#64 := by
  bv_omega

private theorem calloc_bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) :
    a = 0#64 ∧ b = 0#64 := by
  constructor
  · ext i hi; have h' := congrArg (fun x : BitVec 64 => x[i]) h; simp at h'; simp [h'.1]
  · ext i hi; have h' := congrArg (fun x : BitVec 64 => x[i]) h; simp at h'; simp [h'.2]

private theorem calloc_mal0_scan_blk10_exit {runCfg : X86.RunCfg} {P : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postCalloc : List Val → X86.SepProp} {R : X86.SepProp}
    {ptr : BitVec 64} {total rem : Nat}
    (hRem4096 : 4096 ≤ rem) (hRemLe : rem ≤ total)
    (hStep6 : ∀ (v0 : Val) (rdx uninitK : Nat) (scannedBs : List (BitVec 8)),
      (rem - 4096) + rdx ≤ total →
      uninitK + scannedBs.length = rdx →
      (X86.ptsToUninit ptr (rem - 4096) ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 (rem - 4096)) uninitK ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + uninitK)) .full scannedBs ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx)) .full
          (List.replicate (total - ((rem - 4096) + rdx)) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 6
        [v0, Val.int W.w64 (BitVec.ofNat 64 rdx), Val.int W.w64 4096#64,
         Val.int W.w64 ptr, Val.int W.w64 (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx))]) :
    let base := rem - 4096
    (X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * 0)) .full
        (List.replicate (total - (base + 16 * 0)) 0#8) ∗
      (X86.ptsToUninit ptr base ∗ X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * 0) ∗ R)) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
      postCalloc postCalloc (fun o _ => runCfg.onExit o) 10
      [Val.int W.w64 (4096#64 - (ptr + BitVec.ofNat 64 rem)),
       Val.int W.w64 4096#64,
       Val.int W.w64 ptr,
       Val.int W.w64 (ptr + BitVec.ofNat 64 (base + 16 * 0))] := by
  dsimp only
  let base := rem - 4096
  prog_steps_block
  have h0Eq : ptr + BitVec.ofNat 64 (base + 16 * 0) = ptr + BitVec.ofNat 64 (base + 0) := by rfl
  rw [h0Eq]
  refine X86.Entails.trans ?_ (hStep6 _ 0 0 [] (by omega) (by simp))
  have hSub0 : base + 16 * 0 = base + 0 := by omega
  rw [hSub0, show (16 * 0 : Nat) = 0 from rfl, X86.ptsToUninit_zero, X86.ptsTo_nil]
  sep_perm

private theorem calloc_merge16 {ptr : BitVec 64} {total base k' : Nat} {bs0 bs1 : List (BitVec 8)}
    (hPtrLt264 : ptr.toNat + total < 2 ^ 64)
    (hBound : base + 16 * (k' + 1) ≤ total)
    (hbs0z : bs0 = List.replicate 8 0#8)
    (hbs1z : bs1 = List.replicate 8 0#8) :
    let loAddr := ptr + BitVec.ofNat 64 (base + 16 * k')
    let hiAddr := ptr + BitVec.ofNat 64 (base + 16 * k' + 8)
    (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1 ∗
      X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
        (List.replicate (total - (base + 16 * (k' + 1))) 0#8)) ⊢
    X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full
      (List.replicate (total - (base + 16 * k')) 0#8) := by
  let loAddr := ptr + BitVec.ofNat 64 (base + 16 * k')
  let hiAddr := ptr + BitVec.ofNat 64 (base + 16 * k' + 8)
  change (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1 ∗
      X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
        (List.replicate (total - (base + 16 * (k' + 1))) 0#8)) ⊢
    X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full
      (List.replicate (total - (base + 16 * k')) 0#8)
  rw [hbs0z, hbs1z]
  have hA1 : loAddr + BitVec.ofNat 64 8 = hiAddr := by
    dsimp only [loAddr, hiAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA2 : loAddr + BitVec.ofNat 64 16 = ptr + BitVec.ofNat 64 (base + 16 * (k' + 1)) := by
    dsimp only [loAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show base + 16 * k' + 16 = base + 16 * (k' + 1) by omega]
  rw [← hA1, ← X86.sepConj_assoc, ptsTo_replicate_append loAddr 8 8 0#8 (by omega),
    ← hA2, ptsTo_replicate_append loAddr 16 _ 0#8 (by omega)]
  have hSub : 16 + (total - (base + 16 * (k' + 1))) = total - (base + 16 * k') := by omega
  rw [hSub]; exact X86.Entails.rfl

private theorem calloc_ne_base {ptr : BitVec 64} {base k'' : Nat} (hk : k'' + 1 ≤ 256) :
    (ptr + BitVec.ofNat 64 base != ptr + BitVec.ofNat 64 (base + 16 * (k'' + 1))) = true := by
  rw [bne_comm]
  simp only [bne_iff_ne, ne_eq]
  intro hEq
  have h16 : BitVec.ofNat 64 (16 * (k'' + 1)) = 0#64 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hEq
    exact calloc_bv64_add_eq_left_zero hEq
  have hN := congrArg BitVec.toNat h16
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 16 * (k'' + 1) < 2 ^ 64 by omega)] at hN
  omega

private theorem calloc_entails_ite_true {P T F : X86.SepProp} {c : Bool}
    (hc : c = true) (h : P ⊢ T) : P ⊢ (if c = true then T else F) := by
  rw [hc]; exact h

private theorem calloc_entails_ite_false {P T F : X86.SepProp} {c : Bool}
    (hc : c = false) (h : P ⊢ F) : P ⊢ (if c = true then T else F) := by
  rw [hc]; exact h

private theorem calloc_blk9_dispatch {Ppre T F : X86.SepProp} {ptr : BitVec 64} {base k' : Nat}
    (hkLe : k' + 1 ≤ 256)
    (h0 : k' = 0 → Ppre ⊢ F)
    (hS : ∀ k'', k' = k'' + 1 → Ppre ⊢ T) :
    Ppre ⊢ (if (ptr + BitVec.ofNat 64 base != ptr + BitVec.ofNat 64 (base + 16 * k')) = true then T else F) := by
  cases k' with
  | zero =>
    have hDone : (ptr + BitVec.ofNat 64 base != ptr + BitVec.ofNat 64 (base + 16 * 0)) = false := by
      rw [Nat.mul_zero, Nat.add_zero, bne_self_eq_false]
    rw [hDone]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h0 rfl
  | succ k'' =>
    have hNe : (ptr + BitVec.ofNat 64 base != ptr + BitVec.ofNat 64 (base + 16 * (k'' + 1))) = true :=
      calloc_ne_base (by omega)
    rw [hNe]; simp only [↓reduceIte]; exact hS k'' rfl

private theorem calloc_blk9_step {runCfg : X86.RunCfg} {P : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postCalloc : List Val → X86.SepProp} {Ppre : X86.SepProp}
    {a0 a1 a2 a3 a4 a4' : BitVec 64}
    (hStep : a4 - 16#64 = a4')
    (hBranch : Ppre ⊢
      if (a0 != a4') = true then
        wpBlockTerm
          (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
          LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
          postCalloc postCalloc (fun o _ => runCfg.onExit o) 8
          [Val.int W.w64 a0, Val.int W.w64 a1, Val.int W.w64 a2,
           Val.int W.w64 a3, Val.int W.w64 a4']
      else
        wpBlockTerm
          (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
          LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
          postCalloc postCalloc (fun o _ => runCfg.onExit o) 10
          [Val.int W.w64 a1, Val.int W.w64 a2, Val.int W.w64 a3,
           Val.int W.w64 a4']) :
    Ppre ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
      postCalloc postCalloc (fun o _ => runCfg.onExit o) 9
      [Val.int W.w64 a0, Val.int W.w64 a1, Val.int W.w64 a2,
       Val.int W.w64 a3, Val.int W.w64 a4] := by
  prog_steps
  simp only [evalCmpPred, L2.cmpPredInvert]
  rw [hStep]
  exact hBranch

private theorem calloc_sep_pull3 {A B C D E F : X86.SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ ((A ∗ B ∗ E) ∗ (C ∗ D ∗ F)) := by
  sep_perm

private theorem calloc_sep_rot4 {A B C D : X86.SepProp} :
    (A ∗ (B ∗ C ∗ D)) ⊢ (B ∗ C ∗ A ∗ D) := by
  sep_perm

private theorem calloc_mal0_scan_loop8_zero_branch {runCfg : X86.RunCfg} {P : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postCalloc : List Val → X86.SepProp} {R : X86.SepProp}
    {ptr : BitVec 64} {total rem k' : Nat} {bs0 bs1 : List (BitVec 8)}
    (hRem4096 : 4096 ≤ rem) (hRemLe : rem ≤ total) (hPtrLt264 : ptr.toNat + total < 2 ^ 64)
    (hkLe : k' + 1 ≤ 256)
    (hbs0 : bs0.length = 8) (hbs1 : bs1.length = 8)
    (hOr0 : (AsmCore.word64OfBytesLE bs1 0 ||| AsmCore.word64OfBytesLE bs0 0) = 0#64)
    (hStep6 : ∀ (v0 : Val) (rdx uninitK : Nat) (scannedBs : List (BitVec 8)),
      (rem - 4096) + rdx ≤ total →
      uninitK + scannedBs.length = rdx →
      (X86.ptsToUninit ptr (rem - 4096) ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 (rem - 4096)) uninitK ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + uninitK)) .full scannedBs ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx)) .full
          (List.replicate (total - ((rem - 4096) + rdx)) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 6
        [v0, Val.int W.w64 (BitVec.ofNat 64 rdx), Val.int W.w64 4096#64,
         Val.int W.w64 ptr, Val.int W.w64 (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx))])
    (ih : 1 ≤ k' → k' ≤ 256 →
      let base := rem - 4096
      (X86.ptsToUninit ptr base ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full
          (List.replicate (total - (base + 16 * k')) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 8
        [Val.int W.w64 (ptr + BitVec.ofNat 64 base),
         Val.int W.w64 (4096#64 - (ptr + BitVec.ofNat 64 rem)),
         Val.int W.w64 4096#64,
         Val.int W.w64 ptr,
         Val.int W.w64 (ptr + BitVec.ofNat 64 (base + 16 * k'))]) :
    let base := rem - 4096
    let scan := ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))
    let loAddr := ptr + BitVec.ofNat 64 (base + 16 * k')
    let hiAddr := ptr + BitVec.ofNat 64 (base + 16 * k' + 8)
    (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1 ∗ X86.ptsToUninit ptr base ∗
      X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
      X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
        (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
      postCalloc postCalloc (fun o _ => runCfg.onExit o) 9
      [Val.int W.w64 (ptr + BitVec.ofNat 64 base),
       Val.int W.w64 (4096#64 - (ptr + BitVec.ofNat 64 rem)),
       Val.int W.w64 4096#64,
       Val.int W.w64 ptr,
       Val.int W.w64 scan] := by
  dsimp only
  let base := rem - 4096
  let scan := ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))
  let loAddr := ptr + BitVec.ofNat 64 (base + 16 * k')
  let hiAddr := ptr + BitVec.ofNat 64 (base + 16 * k' + 8)
  have hStep16 : scan - 16#64 = loAddr := by
    dsimp only [scan, loAddr]
    rw [show base + 16 * (k' + 1) = (base + 16 * k') + 16 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, calloc_bv64_add_sub_cancel]
  have ⟨hw1, hw0⟩ := calloc_bv64_or_eq_zero hOr0
  have hbs1z : bs1 = List.replicate 8 0#8 := leBytes8_zero_of_decode_zero hbs1 hw1
  have hbs0z : bs0 = List.replicate 8 0#8 := leBytes8_zero_of_decode_zero hbs0 hw0
  have hMerge16 := calloc_merge16 (ptr := ptr) (total := total) (base := base) (k' := k')
    hPtrLt264 (by omega) hbs0z hbs1z
  have hStepZero :
      (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1 ∗ X86.ptsToUninit ptr base ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
          (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R) ⊢
      (X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full
          (List.replicate (total - (base + 16 * k')) 0#8) ∗
        (X86.ptsToUninit ptr base ∗ X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗ R)) := by
    refine X86.Entails.trans calloc_sep_pull3 ?_
    exact X86.sepConj_mono_left _ hMerge16
  refine X86.Entails.trans hStepZero ?_
  refine calloc_blk9_step hStep16 ?_
  refine calloc_blk9_dispatch hkLe (fun hk0 => ?_) (fun k'' hks => ?_)
  · subst hk0
    exact calloc_mal0_scan_blk10_exit hRem4096 hRemLe hStep6
  · subst hks
    exact X86.Entails.trans calloc_sep_rot4 (ih (by omega) (by omega))

private theorem calloc_mal0_scan_loop8 {runCfg : X86.RunCfg} {P : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postCalloc : List Val → X86.SepProp} {R : X86.SepProp}
    {ptr : BitVec 64} {total rem : Nat}
    (hRem4096 : 4096 ≤ rem) (hRemLe : rem ≤ total) (hPtrLt264 : ptr.toNat + total < 2 ^ 64)
    (hStep6 : ∀ (v0 : Val) (rdx uninitK : Nat) (scannedBs : List (BitVec 8)),
      (rem - 4096) + rdx ≤ total →
      uninitK + scannedBs.length = rdx →
      (X86.ptsToUninit ptr (rem - 4096) ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 (rem - 4096)) uninitK ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + uninitK)) .full scannedBs ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx)) .full
          (List.replicate (total - ((rem - 4096) + rdx)) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 6
        [v0, Val.int W.w64 (BitVec.ofNat 64 rdx), Val.int W.w64 4096#64,
         Val.int W.w64 ptr, Val.int W.w64 (ptr + BitVec.ofNat 64 ((rem - 4096) + rdx))]) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 256 →
      let base := rem - 4096
      (X86.ptsToUninit ptr base ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k) ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k)) .full
          (List.replicate (total - (base + 16 * k)) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 8
        [Val.int W.w64 (ptr + BitVec.ofNat 64 base),
         Val.int W.w64 (4096#64 - (ptr + BitVec.ofNat 64 rem)),
         Val.int W.w64 4096#64,
         Val.int W.w64 ptr,
         Val.int W.w64 (ptr + BitVec.ofNat 64 (base + 16 * k))] := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro _ hkLe
    dsimp only
    let base := rem - 4096
    let scan := ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))
    let loAddr := ptr + BitVec.ofNat 64 (base + 16 * k')
    let hiAddr := ptr + BitVec.ofNat 64 (base + 16 * k' + 8)
    have hSplit16 :
        X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * (k' + 1)) =
        (X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
          X86.ptsToUninit loAddr 8 ∗ X86.ptsToUninit hiAddr 8) := by
      have h1 : 16 * (k' + 1) = (16 * k' + 8) + 8 := by omega
      have hA1 : (ptr + BitVec.ofNat 64 base) + BitVec.ofNat 64 (16 * k') = loAddr := by
        dsimp only [loAddr]; rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hA2 : (ptr + BitVec.ofNat 64 base) + BitVec.ofNat 64 (16 * k' + 8) = hiAddr := by
        dsimp only [hiAddr]
        rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [h1, X86.ptsToUninit_add (by omega), X86.ptsToUninit_add (by omega), hA1, hA2]
      sep_perm
    have hHiEq : scan + 0xfffffffffffffff8#64 = hiAddr := by
      dsimp only [scan, hiAddr]
      rw [show base + 16 * (k' + 1) = (base + 16 * k' + 8) + 8 by omega, BitVec.ofNat_add]
      bv_omega
    have hLoEq : scan + 0xfffffffffffffff0#64 = loAddr := by
      dsimp only [scan, loAddr]
      rw [show base + 16 * (k' + 1) = (base + 16 * k') + 16 by omega, BitVec.ofNat_add]
      bv_omega
    have hStep16 : scan - 16#64 = loAddr := by
      dsimp only [scan, loAddr]
      rw [show base + 16 * (k' + 1) = (base + 16 * k') + 16 by omega, BitVec.ofNat_add]
      bv_omega
    have hRdxEq : scan + (4096#64 - (ptr + BitVec.ofNat 64 rem)) = BitVec.ofNat 64 (16 * (k' + 1)) := by
      dsimp only [scan, base]
      have hRemEq : BitVec.ofNat 64 rem = BitVec.ofNat 64 (rem - 4096) + 4096#64 := by
        rw [show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl, ← BitVec.ofNat_add]
        congr 1; omega
      rw [hRemEq, BitVec.ofNat_add]; bv_omega
    refine X86.Entails.trans (by
      rw [hSplit16]
      sep_perm :
      _ ⊢ (X86.ptsToUninit hiAddr 8 ∗
        (X86.ptsToUninit loAddr 8 ∗ X86.ptsToUninit ptr base ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
          X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
            (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R))) ?_
    prog_steps
    refine wpOps_load64_uninit_erased (addr := hiAddr) (by exact hHiEq) fun bs1 hbs1 => ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit loAddr 8 ∗
        (X86.ptsTo hiAddr .full bs1 ∗ X86.ptsToUninit ptr base ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
          X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
            (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R))) ?_
    prog_pure; prog_pure
    refine wpOps_load64_uninit_erased (addr := loAddr) (by exact hLoEq) fun bs0 hbs0 => ?_
    dsimp only [Val.decodeLE]
    prog_steps
    simp only [evalCmpPred, L2.cmpPredInvert]
    by_cases hOr0 : (AsmCore.word64OfBytesLE bs1 0 ||| AsmCore.word64OfBytesLE bs0 0) = 0#64
    · have hCond : (AsmCore.word64OfBytesLE bs1 0 ||| AsmCore.word64OfBytesLE bs0 0 != 0#64) = false := by
        simp [hOr0]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact calloc_mal0_scan_loop8_zero_branch hRem4096 hRemLe hPtrLt264 hkLe hbs0 hbs1 hOr0 hStep6 ih
    · have hCond : (AsmCore.word64OfBytesLE bs1 0 ||| AsmCore.word64OfBytesLE bs0 0 != 0#64) = true := by
        simp [hOr0]
      simp only [hCond, ↓reduceIte]
      rw [hRdxEq]
      have hJoin16 :
          (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1) =
          X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full (bs0 ++ bs1) := by
        have hA : loAddr + BitVec.ofNat 64 bs0.length = hiAddr := by
          rw [hbs0]; dsimp only [loAddr, hiAddr]; rw [BitVec.ofNat_add]; bv_omega
        rw [← hA, ← X86.ptsTo_append (by omega)]
      have hStepDirty :
          (X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1 ∗ X86.ptsToUninit ptr base ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
              (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R) ⊢
          (X86.ptsToUninit ptr base ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * k')) .full (bs0 ++ bs1) ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
              (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R) := by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo loAddr .full bs0 ∗ X86.ptsTo hiAddr .full bs1) ∗
            (X86.ptsToUninit ptr base ∗
              X86.ptsToUninit (ptr + BitVec.ofNat 64 base) (16 * k') ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 (base + 16 * (k' + 1))) .full
                (List.replicate (total - (base + 16 * (k' + 1))) 0#8) ∗ R))) ?_
        rw [hJoin16]; sep_perm
      refine X86.Entails.trans hStepDirty ?_
      exact hStep6 _ (16 * (k' + 1)) (16 * k') (bs0 ++ bs1) (by omega) (by simp [hbs0, hbs1]; omega)

private theorem calloc_mal0_clear_loop6 {runCfg : X86.RunCfg} {P : MidProg}
    {env : ProofLib.X86.Program.X86EnvCtx} {ab : AllocaId → BitVec 64}
    {postCalloc : List Val → X86.SepProp} {R : X86.SepProp}
    {ptr : BitVec 64} {total : Nat}
    (hNo3 : P.fns 3 = none)
    (hMsExt : ∀ dst k bs, env.calls 3 ccSysv6 (memsetFlexZeroFnSpec dst k bs 0).spec)
    (hPost :
      (X86.ptsTo ptr .full (List.replicate total 0#8) ∗ R) ⊢ postCalloc [.int .w64 ptr])
    (hPtrLt264 : ptr.toNat + total < 2 ^ 64) :
    ∀ (rem : Nat), ∀ (v0 : Val) (rdx uninitK : Nat) (scannedBs : List (BitVec 8)),
      rem + rdx ≤ total →
      uninitK + scannedBs.length = rdx →
      (X86.ptsToUninit ptr rem ∗
        X86.ptsToUninit (ptr + BitVec.ofNat 64 rem) uninitK ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (rem + uninitK)) .full scannedBs ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (rem + rdx)) .full
          (List.replicate (total - (rem + rdx)) 0#8) ∗ R) ⊢
      wpBlockTerm
        (progArch x86V4Arch LeakModel.erased P env.toV4 env.callCfg fun o _ => runCfg.onExit o)
        LeakModel.erased env.toV4 env.callCfg callocCert.l2Fn ab
        postCalloc postCalloc (fun o _ => runCfg.onExit o) 6
        [v0, Val.int W.w64 (BitVec.ofNat 64 rdx), Val.int W.w64 4096#64,
         Val.int W.w64 ptr, Val.int W.w64 (ptr + BitVec.ofNat 64 (rem + rdx))] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro v0 rdx uninitK scannedBs hSum hSplit
    have hRdxLt : rdx < 2 ^ 64 := by omega
    have hRemLt : rem < 2 ^ 64 := by omega
    have hDstEq : ptr + BitVec.ofNat 64 (rem + rdx) - BitVec.ofNat 64 rdx =
        ptr + BitVec.ofNat 64 rem := bv64_add_sub_cancel ptr rem rdx
    have hScanAddr :
        (ptr + BitVec.ofNat 64 rem) + BitVec.ofNat 64 uninitK =
        ptr + BitVec.ofNat 64 (rem + uninitK) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hDstBound : (ptr + BitVec.ofNat 64 rem).toNat + (uninitK + scannedBs.length) ≤ 2 ^ 64 := by
      have h1 : (ptr + BitVec.ofNat 64 rem).toNat = ptr.toNat + rem := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt,
          Nat.mod_eq_of_lt (by omega)]
      omega
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
      (sym := 3) (cc := ccSysv6)
      (spec := (memsetFlexZeroFnSpec (ptr + BitVec.ofNat 64 rem) uninitK scannedBs 0).spec)
      (F := X86.ptsToUninit ptr rem ∗
        X86.ptsTo (ptr + BitVec.ofNat 64 (rem + rdx)) .full
          (List.replicate (total - (rem + rdx)) 0#8) ∗ R)
      hNo3 (hMsExt (ptr + BitVec.ofNat 64 rem) uninitK scannedBs)
      ?_ (fun msRets => ?_)
    · change _ ⊢ (_ ∗ _)
      dsimp only [memsetFlexZeroFnSpec, envGetList, envGet]
      norm_l2
      rw [hDstEq, hScanAddr]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit (ptr + BitVec.ofNat 64 rem) uninitK ∗
          X86.ptsTo (ptr + BitVec.ofNat 64 (rem + uninitK)) .full scannedBs) ∗ _)) ?_
      refine X86.sepConj_mono_left _
        (X86.pure_sepConj_intro_left
          ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRdxLt]; omega, hDstBound⟩
          X86.Entails.rfl)
    · change ((_ ∗ _) ∗ _) ⊢ _
      refine pure_sep_left_elim fun hMs => ?_
      subst hMs
      have hMergeZeros :
          (X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (uninitK + scannedBs.length) 0#8) ∗
            X86.ptsToUninit ptr rem ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 (rem + rdx)) .full
              (List.replicate (total - (rem + rdx)) 0#8) ∗ R) ⊢
          (X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗
            X86.ptsToUninit ptr rem ∗ R) := by
        rw [hSplit]
        have hA : (ptr + BitVec.ofNat 64 rem) + BitVec.ofNat 64 rdx =
            ptr + BitVec.ofNat 64 (rem + rdx) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        have hEq :
            (X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate rdx 0#8) ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 (rem + rdx)) .full
                (List.replicate (total - (rem + rdx)) 0#8)) =
            X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) := by
          rw [← hA, ptsTo_replicate_append _ _ _ _ (by omega)]
          congr 2; omega
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate rdx 0#8) ∗
            X86.ptsTo (ptr + BitVec.ofNat 64 (rem + rdx)) .full
              (List.replicate (total - (rem + rdx)) 0#8)) ∗
            (X86.ptsToUninit ptr rem ∗ R))) ?_
        rw [hEq]; exact X86.Entails.rfl
      refine X86.Entails.trans hMergeZeros ?_
      prog_steps
      simp only [bv64_add_sub_left]
      by_cases hRemSmall : rem ≤ 4095
      · have hRUle : (BitVec.ofNat 64 rem).ule 4095#64 = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt]
          exact decide_eq_true (by omega)
        simp only [hRUle, ↓reduceIte]
        prog_steps
        refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
          (sym := 3) (cc := ccSysv6)
          (spec := (memsetFlexZeroFnSpec ptr rem [] 0).spec)
          (F := X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗ R)
          hNo3 (hMsExt ptr rem []) ?_ (fun ms2Rets => ?_)
        · change _ ⊢ (_ ∗ _)
          dsimp only [memsetFlexZeroFnSpec, envGetList, envGet]
          norm_l2
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit ptr rem ∗ _)) ?_
          refine X86.sepConj_mono_left _ ?_
          rw [X86.ptsTo_nil, X86.sepConj_emp]
          exact X86.pure_sepConj_intro_left
            ⟨trivial, rfl,
              by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt],
              by simp; omega⟩
            X86.Entails.rfl
        · change ((_ ∗ _) ∗ _) ⊢ _
          refine pure_sep_left_elim fun hMs2 => ?_
          subst hMs2
          simp only [List.length_nil, Nat.add_zero]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.ptsTo ptr .full (List.replicate rem 0#8) ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8)) ∗ R)) ?_
          rw [ptsTo_replicate_append _ _ _ _ (by omega),
            Nat.add_sub_cancel' (by omega : rem ≤ total)]
          exact hPost
      · have hRem4096 : 4096 ≤ rem := by omega
        have hRUle : (BitVec.ofNat 64 rem).ule 4095#64 = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt]
          exact decide_eq_false (by omega)
        simp only [hRUle, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hPageStart :
            ptr + BitVec.ofNat 64 rem + 18446744073709547520#64 =
            ptr + BitVec.ofNat 64 (rem - 4096) := by
          have hEq : BitVec.ofNat 64 rem = BitVec.ofNat 64 (rem - 4096) + 4096#64 := by
            rw [show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl, ← BitVec.ofNat_add]
            congr 1; omega
          rw [hEq]; bv_omega
        have hScanStart : ptr + BitVec.ofNat 64 rem = ptr + BitVec.ofNat 64 ((rem - 4096) + 16 * 256) := by
          congr 2; omega
        rw [hPageStart]
        have hCall8 := calloc_mal0_scan_loop8 (runCfg := runCfg) (P := P) (env := env) (ab := ab)
          (postCalloc := postCalloc) (R := R) (ptr := ptr) (total := total) (rem := rem)
          hRem4096 (by omega) hPtrLt264
          (fun v0' rdx' uk' sbs' hS' hSp' => ih (rem - 4096) (by omega) v0' rdx' uk' sbs' hS' hSp')
          256 (by omega) (by omega)
        dsimp only at hCall8
        rw [← hScanStart] at hCall8
        have hSplitPage :
            (X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗
              X86.ptsToUninit ptr rem ∗ R) ⊢
            (X86.ptsToUninit ptr (rem - 4096) ∗
              X86.ptsToUninit (ptr + BitVec.ofNat 64 (rem - 4096)) (16 * 256) ∗
              X86.ptsTo (ptr + BitVec.ofNat 64 rem) .full
                (List.replicate (total - ((rem - 4096) + 16 * 256)) 0#8) ∗ R) := by
          have hU : X86.ptsToUninit ptr rem =
              (X86.ptsToUninit ptr (rem - 4096) ∗
                X86.ptsToUninit (ptr + BitVec.ofNat 64 (rem - 4096)) (16 * 256)) := by
            rw [← X86.ptsToUninit_add (by omega)]
            congr 1; omega
          have hIdx : (rem - 4096) + 16 * 256 = rem := by omega
          rw [hU, hIdx]; sep_perm
        exact X86.Entails.trans hSplitPage hCall8

/-- Full-range ProofLib V5 proof of `calloc(nmemb, size)` (`1 ≤ nmemb * size ≤ maxReq`,
    no 64-bit multiplication overflow), handling both `__malloc_allzerop = 1` fast return,
    `total ≤ 4095` tail-call `memset`, and `4096 ≤ total` `mal0_clear` multi-page scanning. -/
theorem calloc_of_malloc_allzerop_fnSpecAt {runCfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {heap : Nat → Nat → X86.SepProp}
    {block : BitVec 64 → Nat → Bool → X86.SepProp}
    {blockOut : BitVec 64 → Nat → X86.SepProp}
    (physAvail slotsAvail mallocStackNeed allzeropStackNeed : Nat)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ)
    (qRep : Dfrac := .discarded)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hRep : ctx ⊢ X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32)
    (hMallocDef : pl.isUndefWeakTarget (.sym "malloc" false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hAllzeropDef : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hRepDef : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false)
    (hMalloc : FnSpecAt runCfg (pl.symAddr "malloc") ctx
      (mallocCalleeForCallocFnSpec heap block physAvail slotsAvail mallocStackNeed maxReq))
    (hMemset : ∀ dst n, FnSpecAt runCfg (pl.symAddr "memset") ctx (memsetUninitFnSpec dst 0#8 n))
    (hAllzerop : ∀ ptr req isZero phys' slots',
      FnSpecAt runCfg (pl.symAddr "__malloc_allzerop") ctx
        (allzeropBoolFnSpec ptr isZero (block ptr req isZero ∗ heap phys' slots') allzeropStackNeed))
    (hBlockForget : ∀ ptr req isZero, block ptr req isZero ⊢ blockOut ptr req) :
    FnSpecAt runCfg (pl.atomAddr callocAtomId) ctx
      (callocFnSpec heap blockOut physAvail slotsAvail
        (max mallocStackNeed allzeropStackNeed + 32) maxReq) := by
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let sn := max mallocStackNeed allzeropStackNeed + 32
  let cert : X86AtomCert := { callocCert with stackNeed := sn }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed callocCert_ok (by rw [callocCert_stackNeed_eq]; omega)
  let mallocSpec :=
    (mallocCalleeForCallocFnSpec heap block physAvail slotsAvail mallocStackNeed maxReq).spec
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr callocAtomId
        else if s = 1 then pl.symAddr "malloc"
        else if s = 2 then pl.symAddr "__malloc_replaced"
        else if s = 3 then pl.symAddr "memset"
        else if s = 4 then pl.symAddr "___errno_location"
        else pl.symAddr "__malloc_allzerop"
      calls := fun s cId sp =>
        cId = ccSysv6 ∧ (
          (s = 1 ∧ sp = mallocSpec) ∨
          (s = 3 ∧ ∃ dst k bs, sp = (memsetFlexZeroFnSpec dst k bs 0).spec) ∨
          (s = 5 ∧ ∃ ptr req isZero phys' slots',
            sp = (allzeropBoolFnSpec ptr isZero (block ptr req isZero ∗ heap phys' slots') allzeropStackNeed).spec))
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then sn
        else if s = 1 then mallocStackNeed
        else if s = 5 then allzeropStackNeed
        else 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, hCase⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk
      cases hLk
      rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, dst, k, bs, rfl⟩ | ⟨rfl, ptr, req, isZero, phys', slots', rfl⟩
      · exact hMalloc
      · exact memset_flex_zero_of_uninit dst k bs 0 (hMemset dst (k + bs.length))
      · exact hAllzerop ptr req isZero phys' slots'
    · exact x86LowerCert_of_check lookup_sysv6Cc hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases callocCert_callees_mem c hc with
              ⟨hId, hTgt, hOff, _⟩ | ⟨hId, hTgt, hOff, _⟩ | ⟨hId, hTgt, hOff, _⟩ |
              ⟨hId, hTgt, hOff, _⟩ | ⟨hId, hTgt, hOff, _⟩
            · rw [hTgt, hOff]; exact ⟨hMallocDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]; exact ⟨hMemsetDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]; exact ⟨hErrnoDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]; exact ⟨hAllzeropDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [hTgt, hOff]; exact ⟨hMemsetDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            rcases callocCert_callees_mem c hc with
              ⟨hId, _, _, hTail⟩ | ⟨hId, _, _, hTail⟩ | ⟨hId, _, _, hTail⟩ |
              ⟨hId, _, _, hTail⟩ | ⟨hId, _, _, hTail⟩ <;>
            · dsimp only [cert]; rw [hTail, hId, callocCert_frameSize_eq]; simp [env, sn]; try omega
          dataRefAddrs := fun d hd => by
            rcases callocCert_dataRefs_mem d hd with ⟨hId, hTgt, hOff⟩
            rw [hTgt, hOff]
            exact ⟨hRepDef, by rw [hSym, hId]; simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩ }
        callocCert_base
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [callocFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w0 mBv =>
    cases w0 with
    | w64 =>
      cases a1 with
      | int w1 nBv =>
        cases w1 with
        | w64 =>
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun hPre => ?_
          rcases hPre with ⟨hTot1, hTot64, hTotMax, hPhys, hSlots⟩
          let total := mBv.toNat * nBv.toNat
          have hNNe : nBv ≠ 0#64 := fun h0 => by
            have : nBv.toNat = 0 := by rw [h0]; rfl
            simp [this] at hTot1
          refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
          dsimp only [cert, X86AtomCert.toMidFn]
          prog_steps
          norm_l2
          have hNAnd : ((nBv &&& nBv) == 0#64) = false := by simp [BitVec.and_self, hNNe]
          simp only [hNAnd, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          have hDiv0 : mBv.toNat * nBv.toNat / 2 ^ W.w64.bits = 0 :=
            Nat.div_eq_of_lt (by simpa [W.bits] using hTot64)
          simp only [hDiv0, show (BitVec.ofNat W.w64.bits 0 != 0#64) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          prog_steps
          have hMulNat : (mBv * nBv).toNat = total := by
            rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by simpa [W.bits] using hTot64)]
          have hMulNat' : (nBv * mBv).toNat = total := by
            rw [BitVec.mul_comm]; exact hMulNat
          refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
            (sym := 1) (cc := ccSysv6) (spec := mallocSpec) (F := env.ctx)
            (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
            ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ?_ (fun rets => ?_)
          · change _ ⊢ (_ ∗ _)
            dsimp only [mallocSpec, mallocCalleeForCallocFnSpec, envGetList, envGet]
            norm_l2
            refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ X86.Entails.rfl)
            have hEq : (mBv * nBv).toNat = mBv.toNat * nBv.toNat := hMulNat
            have hEq' : (nBv * mBv).toNat = mBv.toNat * nBv.toNat := hMulNat'
            try (rw [hEq]; exact ⟨hTot1, hTotMax, hPhys, hSlots⟩)
            try (rw [hEq']; exact ⟨hTot1, hTotMax, hPhys, hSlots⟩)
          · change (_ ∗ _) ⊢ _
            dsimp only [mallocSpec, mallocCalleeForCallocFnSpec, envGetList, envGet]
            norm_l2
            rcases rets with _ | ⟨r0, _ | ⟨_, _⟩⟩
            · exact X86.pure_sepConj_elim_left False.elim
            · cases r0 with
              | int wr ptr =>
                cases wr with
                | w64 =>
                  rw [X86.sepExists_sepConj_left]
                  refine X86.sepExists_elim fun isZero => ?_
                  rw [X86.sepConj_assoc]
                  refine X86.pure_sepConj_elim_left fun hPtr => ?_
                  rcases hPtr with ⟨hPtrNe, hPtr16, hPtrVa, hPtr64⟩
                  have hMulEq : (mBv * nBv).toNat = mBv.toNat * nBv.toNat := hMulNat
                  have hMulEq' : (nBv * mBv).toNat = mBv.toNat * nBv.toNat := hMulNat'
                  try simp only [hMulEq] at hPtrVa hPtr64 ⊢
                  try simp only [hMulEq'] at hPtrVa hPtr64 ⊢
                  prog_steps
                  have hPtrAnd : (ptr &&& ptr == 0#64) = false := by simp [BitVec.and_self, hPtrNe]
                  simp only [hPtrAnd, Bool.false_eq_true, ↓reduceIte]
                  prog_steps
                  refine X86.Entails.trans (X86.sepConj_mono_right _ hRep) ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (X86.ptsToU32 (pl.symAddr "__malloc_replaced") qRep 0#32 ∗ _)) ?_
                  dsimp only [X86.ptsToU32]
                  prog_steps
                  refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
                    (sym := 5) (cc := ccSysv6)
                    (spec := (allzeropBoolFnSpec ptr isZero
                      (block ptr total isZero ∗
                        heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total))
                      allzeropStackNeed).spec)
                    (F := (if isZero then X86.ptsTo ptr .full (List.replicate total 0#8)
                           else X86.ptsToUninit ptr total) ∗
                          X86.ptsTo (pl.symAddr "__malloc_replaced") qRep (AsmCore.leBytes32 0#32))
                    (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
                    ⟨rfl, Or.inr (Or.inr ⟨rfl, ptr, total, isZero,
                      physAvail - Pure.mallocPhysCost total, slotsAvail - Pure.mallocSlotsCost total, rfl⟩)⟩
                    ?_ (fun azRets => ?_)
                  · change _ ⊢ (_ ∗ _)
                    dsimp only [allzeropBoolFnSpec, envGetList, envGet]
                    norm_l2
                    refine X86.Entails.trans (by sep_perm :
                      _ ⊢ ((block ptr total isZero ∗
                        heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)) ∗
                        ((if isZero then X86.ptsTo ptr .full (List.replicate total 0#8)
                          else X86.ptsToUninit ptr total) ∗
                         X86.ptsTo (pl.symAddr "__malloc_replaced") qRep (AsmCore.leBytes32 0#32)))) ?_
                    exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left trivial X86.Entails.rfl)
                  · change (_ ∗ _) ⊢ _
                    dsimp only [allzeropBoolFnSpec]
                    rw [X86.sepConj_assoc]
                    refine X86.pure_sepConj_elim_left fun hAz => ?_
                    subst hAz
                    cases isZero with
                    | true =>
                      simp only [↓reduceIte]
                      prog_steps
                      norm_l2
                      simp only [show (BitVec.truncate W.w32.bits 1#64 &&& 1#W.w32.bits == 0#32) = false from rfl,
                        Bool.false_eq_true, ↓reduceIte]
                      prog_steps
                      norm_l2
                      refine X86.pure_sepConj_intro_left ⟨hPtrNe, hPtr16, hPtrVa, hPtr64⟩ ?_
                      refine X86.Entails.trans (by sep_perm :
                        _ ⊢ ((X86.ptsTo ptr .full (List.replicate total 0#8) ∗
                          block ptr total true ∗
                          heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)) ∗
                          X86.ptsTo (pl.symAddr "__malloc_replaced") qRep (AsmCore.leBytes32 0#32))) ?_
                      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                      exact X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (hBlockForget ptr total true))
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      prog_steps
                      by_cases hSmall : total ≤ 4095
                      · have hUle : (mBv * nBv).ule 0xfff#64 = true := by
                          simp only [BitVec.ule, hMulNat, BitVec.toNat_ofNat]
                          exact decide_eq_true (by omega)
                        simp only [hUle, ↓reduceIte]
                        prog_steps
                        refine wpProgTerm_tailCall_ext (A := x86V4Arch) (ext := env.toV4) (P := P)
                          (sym := 3) (cc := ccSysv6)
                          (spec := (memsetFlexZeroFnSpec ptr total [] 0).spec)
                          (F := block ptr total false ∗
                            heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total))
                          (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
                          ⟨rfl, Or.inr (Or.inl ⟨rfl, ptr, total, [], rfl⟩)⟩ ?_ (fun msRets => ?_)
                        · change _ ⊢ (_ ∗ _)
                          dsimp only [memsetFlexZeroFnSpec, envGetList, envGet]
                          norm_l2
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ ((X86.ptsToUninit ptr total ∗
                              (block ptr total false ∗
                                heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total))) ∗
                              X86.ptsTo (pl.symAddr "__malloc_replaced") qRep (AsmCore.leBytes32 0#32))) ?_
                          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                          refine X86.sepConj_mono_left _ ?_
                          rw [X86.ptsTo_nil, X86.sepConj_emp]
                          exact X86.pure_sepConj_intro_left
                            ⟨trivial, rfl, by simp [hMulNat], by simp; exact hPtr64⟩
                            X86.Entails.rfl
                        · change (_ ∗ _) ⊢ _
                          dsimp only [memsetFlexZeroFnSpec]
                          rw [X86.sepConj_assoc]
                          refine X86.pure_sepConj_elim_left fun hMs => ?_
                          subst hMs
                          simp only [List.length_nil, Nat.add_zero]
                          refine X86.pure_sepConj_intro_left ⟨hPtrNe, hPtr16, hPtrVa, hPtr64⟩ ?_
                          exact X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (hBlockForget ptr total false))
                      · have hLarge : 4096 ≤ total := by omega
                        have hUle : (mBv * nBv).ule 0xfff#64 = false := by
                          simp only [BitVec.ule, hMulNat, BitVec.toNat_ofNat]
                          exact decide_eq_false (by omega)
                        simp only [hUle, Bool.false_eq_true, ↓reduceIte]
                        prog_steps_block
                        norm_l2
                        -- Drop `__malloc_replaced` before entering the `mal0_clear` loop
                        refine X86.Entails.trans (by sep_perm :
                          _ ⊢ ((X86.ptsToUninit ptr total ∗
                            block ptr total false ∗
                            heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)) ∗
                            X86.ptsTo (pl.symAddr "__malloc_replaced") qRep (AsmCore.leBytes32 0#32))) ?_
                        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                        -- Enter Block 6 for the initial tail `[cur0, ptr + total)`
                        have hPtrLt264 : ptr.toNat + total < 2 ^ 64 :=
                          Nat.lt_of_le_of_lt hPtrVa (by decide)
                        let endPtr := ptr + mBv * nBv
                        have hEndNat : endPtr.toNat = ptr.toNat + total := by
                          dsimp only [endPtr]
                          rw [BitVec.toNat_add, hMulNat, Nat.mod_eq_of_lt (by simpa [W.bits] using hPtrLt264)]
                        let tailLen := endPtr.toNat % 4096
                        have hTailLe : tailLen ≤ total := by
                          have : tailLen < 4096 := Nat.mod_lt _ (by decide)
                          omega
                        have hTailBv :
                            BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits endPtr &&& 4095#32) =
                            BitVec.ofNat 64 tailLen := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [tailLen, W.bits, BitVec.zeroExtend, BitVec.truncate,
                            BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
                            show (4095 : Nat) % 2 ^ 32 = 2 ^ 12 - 1 from rfl,
                            Nat.and_two_pow_sub_one_eq_mod]
                          have hlt : endPtr.toNat % 4096 < 2 ^ 64 := by
                            have := Nat.mod_lt endPtr.toNat (by decide : 0 < 4096); omega
                          have hMod : endPtr.toNat % 2 ^ 32 % 4096 = endPtr.toNat % 4096 := by omega
                          rw [hMod, Nat.mod_eq_of_lt hlt]
                        have hEndEq : ptr + BitVec.ofNat 64 (total - tailLen + tailLen) = endPtr := by
                          rw [Nat.sub_add_cancel hTailLe]
                          dsimp only [endPtr]
                          rw [show BitVec.ofNat 64 total = mBv * nBv from
                            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTot64, hMulNat])]
                        change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 6
                          [_, Val.int W.w64 (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits endPtr &&& 4095#32)),
                           Val.int W.w64 4096#64, Val.int W.w64 ptr, Val.int W.w64 endPtr]
                        rw [hTailBv, ← hEndEq]
                        have hSplitInit : X86.ptsToUninit ptr total =
                            (X86.ptsToUninit ptr (total - tailLen) ∗
                              X86.ptsToUninit (ptr + BitVec.ofNat 64 (total - tailLen)) tailLen) := by
                          rw [← X86.ptsToUninit_add (by omega), Nat.sub_add_cancel hTailLe]
                        rw [hSplitInit]
                        refine X86.Entails.trans ?_
                          (calloc_mal0_clear_loop6 (runCfg := runCfg) (P := P) (env := env) (ab := ab)
                            (R := block ptr total false ∗
                              heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total))
                            (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
                            (fun d k bs => ⟨rfl, Or.inr (Or.inl ⟨rfl, d, k, bs, rfl⟩)⟩)
                            (by
                              refine X86.pure_sepConj_intro_left ⟨hPtrNe, hPtr16, hPtrVa, hPtr64⟩ ?_
                              exact X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (hBlockForget ptr total false)))
                            hPtrLt264 (total - tailLen) _ tailLen tailLen [] (by omega) (by simp))
                        rw [Nat.sub_add_cancel hTailLe, Nat.sub_self, List.replicate_zero, X86.ptsTo_nil]
                        sep_perm
                | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
              | _ => exact X86.pure_sepConj_elim_left False.elim
            · cases r0 with
              | int w _ => cases w <;> exact X86.pure_sepConj_elim_left False.elim
              | _ => exact X86.pure_sepConj_elim_left False.elim
        | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
      | _ => exact X86.pure_sepConj_elim_left False.elim
    | w8 | w16 | w32 => exact X86.pure_sepConj_elim_left False.elim
  | _ => exact X86.pure_sepConj_elim_left False.elim

end

end VerifiedLibraries.MallocngX86
