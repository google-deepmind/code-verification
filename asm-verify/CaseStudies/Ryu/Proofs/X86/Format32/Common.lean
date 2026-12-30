/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables
public import CaseStudies.Ryu.Generated.RyuX86Atoms
public import CaseStudies.Ryu.Generated.RyuX86Format32Certs
public import CaseStudies.Ryu.Proofs.Math.F2DModel
public import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Program.Tiers

import CaseStudies.Ryu.Proofs.Math.Render32Length
import ProofLib.X86.Lowering.Cert

/-!
# Shared V5 Infrastructure for `format32` (`CaseStudies.Ryu.Proofs.X86.Format32.Common`)

Defines the shared `MidProg`, `X86EnvCtx`, `X86ProgLinked` witness, block-level WP abbreviation,
stack-alloca framing, `.rodata` load helpers (`pow5Split`, `invPow5Split`, `digitTable`), and
buffer load/store helpers reused across all `Format32` submodules.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open AtomSep (Dfrac)
open AtomSep.Pure (writeSlice)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu (ryuLayout32)
open CaseStudies.Ryu.Format32Pretty (signBytes)
open CaseStudies.Ryu.X86
open scoped X86.SepNotation

public section

/-- `MidProg` containing the single lowered `format32` atom (`sym := 0`). -/
@[expose] def fmt32Prog : MidProg := MidProg.empty.add 0 rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn

/-- `X86EnvCtx` wiring `format32`, `.rodata` tables, and `memmove`. -/
@[expose] def fmt32Env (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) : ProofLib.X86.Program.X86EnvCtx :=
  { symAddr := fun s =>
      if s = 0 then pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom.id
      else if s = 1 then pl.atomAddr invPow5SplitAtomId + 8#64
      else if s = 2 then pl.atomAddr pow5SplitAtomId + 8#64
      else if s = 3 then pl.atomAddr digitTableAtomId else pl.symAddr "memmove"
    callConvs := x86CertCallConvTable
    calls := fun s cId sp => s = 4 ∧ cId = ccSysv6 ∧ ∃ buf bs dstOff srcOff, sp = memmoveSpec buf bs dstOff srcOff
    callsInd := fun _ _ _ => False, ctx := ctx, ctxPers := inferInstance
    stackOf := fun s => if s = 0 then 80 else 0, tls := tls }

abbrev fmt32Arch (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx] (tls : Option (BitVec 64)) : V4Arch X86.SepProp :=
  progArch x86V4Arch .erased fmt32Prog (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg (fun o _ => runCfg.onExit o)

@[expose] def fmt32Post (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64) : List Val → X86.SepProp := fun rets =>
  |==> (midAllocaRes x86V4Arch.logic rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn.allocas ab ∗
    match rets with
    | [.int .w64 rlen] => ∃ₛ buf1 : List (BitVec 8),
        ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = (render32 x).length ∧ rlen.toNat ≤ ryuMaxF32Len ∧ buf1.take rlen.toNat = render32 x⌝ ∗
        X86.ptsTo p .full buf1
    | _ => ⌜False⌝)

abbrev fmt32Wp (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64) (blk : BlockId) (args : List Val) : X86.SepProp :=
  wpBlockTerm (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg
    rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn ab (fmt32Post x p ab) (fmt32Post x p ab) (fun o _ => runCfg.onExit o) blk args

abbrev fmt32WpL2 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64) (blk : BlockId) (args : List Val) : X86.SepProp :=
  wpBlockTerm (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg
    rNvNtCshBn3uuIH8zE_3ryu6pretty8format32L2Fn ab (fmt32Post x p ab) (fmt32Post x p ab) (fun o _ => runCfg.onExit o) blk args

@[expose] def fmt32Spill (ab : AllocaId → BitVec 64) (s1 s2 : BitVec 64) : X86.SepProp :=
  X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s1) ∗ X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 s2)

@[expose] def fmt32RoTables (pl : LinkPlacement) : X86.SepProp :=
  X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
  X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
  X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes

instance instSepPersistentFmt32RoTables (pl : LinkPlacement) : X86.SepPersistent (fmt32RoTables pl) := by
  unfold fmt32RoTables; infer_instance

structure Fmt32OutSpec (x : BitVec 32) (ab : AllocaId → BitVec 64) (sign : Bool) (buf : List (BitVec 8)) (d : Nat) (k : Int) : Prop where
  hBound : (ab 0).toNat + 24 ≤ 2 ^ 64
  hLen : buf.length = ryuBufferBytes
  hd1 : 1 ≤ d
  hd2 : d < 10 ^ 9
  hkLo : -45 ≤ k
  hkHi : k ≤ 38
  hSignBuf : buf.take sign.toNat = signBytes sign
  hRend : render32 x = ryuLayout32 sign d k

theorem Fmt32OutSpec.withBuf {x ab sign buf buf' d k} (h : Fmt32OutSpec x ab sign buf d k)
    (hLen : buf'.length = ryuBufferBytes) (hSignBuf : buf'.take sign.toNat = signBytes sign) : Fmt32OutSpec x ab sign buf' d k :=
  ⟨h.hBound, hLen, h.hd1, h.hd2, h.hkLo, h.hkHi, hSignBuf, h.hRend⟩

/-- Continuation contract for the pretty-printer dispatcher at `B58`. -/
abbrev Fmt32PrettyCont (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64)
    (s1 s2 : BitVec 64) (sign : Bool) (buf : List (BitVec 8)) (d : Nat) (k : Int) : Prop :=
  ∀ (u4 u5 : BitVec 64),
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 58 [.int .w64 (BitVec.ofNat 64 (decimalLength d)), .int .w64 (BitVec.ofNat 64 d),
        .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)]

/-- Continuation contract for the Step 4 common branch at `B35`. -/
abbrev Fmt32CommonCont (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64)
    (s1 s2 : BitVec 64) (sign : Bool) (buf : List (BitVec 8)) (s : F2DStep3) : Prop :=
  ∀ {vrRaw vmRaw e10Raw lrdRaw vpRaw : BitVec 64},
    s.vmTz = false ∧ s.vrTz = false → s.vr < 2 ^ 32 → s.vp < 2 ^ 32 → s.vm < 2 ^ 32 → s.lrd < 10 →
    BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr → BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp →
    BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm → BitVec.truncate 32 e10Raw = BitVec.ofInt 32 s.e10 →
    BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 s.lrd →
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 35 [.int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw]

/-- Continuation contract for the Step 4 general branch at `B42`. -/
abbrev Fmt32GeneralCont (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64)
    (s1 s2 : BitVec 64) (sign : Bool) (buf : List (BitVec 8)) (s : F2DStep3) (acceptBounds : Bool) : Prop :=
  ∀ {vrTzRaw vmTzRaw vrRaw vmRaw e10Raw lrdRaw vpRaw notAccRaw : BitVec 64},
    (s.vmTz = true ∨ s.vrTz = true) → s.Sane → s.vr < 2 ^ 32 → s.vp < 2 ^ 32 → s.vm < 2 ^ 32 → s.lrd < 10 →
    BitVec.truncate 8 vrTzRaw = (if s.vrTz then 1#8 else 0#8) → BitVec.truncate 8 vmTzRaw = (if s.vmTz then 1#8 else 0#8) →
    BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr → BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp →
    BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm → BitVec.truncate 32 e10Raw = BitVec.ofInt 32 s.e10 →
    BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 s.lrd → ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds →
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 42 [.int .w64 vrTzRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 notAccRaw]

section
variable {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]

theorem fmt32_fn_eq_l2 : rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn = rNvNtCshBn3uuIH8zE_3ryu6pretty8format32L2Fn := rfl

theorem fmt32_wp_to_l2 {x p ab blk args P} (h : P ⊢ fmt32WpL2 runCfg pl ctx tls x p ab blk args) : P ⊢ fmt32Wp runCfg pl ctx tls x p ab blk args :=
  Eq.subst (motive := fun fn => P ⊢ wpBlockTerm (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4
    (fmt32Env pl ctx tls).callCfg fn ab (fmt32Post x p ab) (fmt32Post x p ab) (fun o _ => runCfg.onExit o) blk args) fmt32_fn_eq_l2.symm h

theorem fmt32_wp_from_l2 {x p ab blk args P} (h : P ⊢ fmt32Wp runCfg pl ctx tls x p ab blk args) : P ⊢ fmt32WpL2 runCfg pl ctx tls x p ab blk args :=
  Eq.subst (motive := fun fn => P ⊢ wpBlockTerm (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4
    (fmt32Env pl ctx tls).callCfg fn ab (fmt32Post x p ab) (fmt32Post x p ab) (fun o _ => runCfg.onExit o) blk args) fmt32_fn_eq_l2 h

theorem fmt32Linked (hCode : ctx ⊢ CodeAtomLoaded rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded (AsmCore.leBytes64 (pl.symAddr "memmove")))
    (hMemmove : ∀ buf bs dstOff srcOff, FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveFnSpec buf bs dstOff srcOff tls)) :
    X86ProgLinked runCfg .erased fmt32Prog (fmt32Env pl ctx tls) := by
  refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysvFloat1Cc (fun envCtx hSym _ hCal => ?_)
  · rcases hCall with ⟨rfl, rfl, buf, bs, dstOff, srcOff, rfl⟩
    rw [show (fmt32Env pl ctx tls).callConvs = x86CertCallConvTable from rfl, lookup_cert_sysv6Cc] at hLk; cases hLk; exact hMemmove buf bs dstOff srcOff
  · refine rNvNtCshBn3uuIH8zE_3ryu6pretty8format32LowerCert (calleeStack := (fmt32Env pl ctx tls).stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hMemmoveDef, by rw [hSym]; simp [fmt32Env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hSym]; simpa [fmt32Env] using hMemmoveGot
        calleeStacks := fun c hc => by simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp [fmt32Env, rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert]
        dataRefAddrs := fun d hd => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by rw [hSym]; simp [fmt32Env]; rfl⟩
        dataRefGotSlots := fun d hd hGot => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hGot
        callIndSound := fun h => by
          simp [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert] at h
        switchTables := fun _ h => by
          simp [rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert] at h }

theorem fmt32_symAddr_1 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (fmt32Arch runCfg pl ctx tls).symAddr (fmt32Env pl ctx tls).toV4 1 = pl.atomAddr invPow5SplitAtomId + 8#64 := rfl
theorem fmt32_symAddr_2 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (fmt32Arch runCfg pl ctx tls).symAddr (fmt32Env pl ctx tls).toV4 2 = pl.atomAddr pow5SplitAtomId + 8#64 := rfl
theorem fmt32_symAddr_3 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (fmt32Arch runCfg pl ctx tls).symAddr (fmt32Env pl ctx tls).toV4 3 = pl.atomAddr digitTableAtomId := rfl
theorem bv64_ofInt_zero_eq : BitVec.ofInt 64 0 = 0#64 := by decide

theorem fmt32Spill_reclaim (ab : AllocaId → BitVec 64) (s1 s2 : BitVec 64) (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) :
    fmt32Spill ab s1 s2 ⊢ |==> midAllocaRes x86V4Arch.logic rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Cert.toMidFn.fn.allocas ab := by
  unfold fmt32Spill
  change (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s1) ∗ X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 s2)) ⊢
    |==> (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s1) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes64 s1)
  have h2 : X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 s2) ⊢ |==> X86.ptsToUninit (ab 0 + 16#64) 8 := by simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 16#64) (AsmCore.leBytes64 s2)
  refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _) (X86.sepConj_mono h1 h2))
    (X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)))
  rw [← X86.sepConj_assoc, ← X86.ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64), ← X86.ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
  exact X86.pure_sepConj_intro_left hBound (by sep_perm)

theorem fmt32_exit_b98 {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64} {s1 s2 rlen : BitVec 64} {buf1 : List (BitVec 8)} {F : X86.SepProp}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf1.length = ryuBufferBytes) (hRlen : rlen.toNat = (render32 x).length) (hTake : buf1.take rlen.toNat = render32 x) :
    (F ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf1) ⊢ fmt32Wp runCfg pl ctx tls x p ab 98 [.int .w64 rlen] := by
  dsimp only [fmt32Wp]; prog_steps; dsimp only [fmt32Post]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (fmt32Spill_reclaim ab s1 s2 hBound))
      (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.sepConj_mono_right _ ?_))))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf1)
  exact X86.pure_sepConj_intro_left ⟨hLen, hRlen, by rw [hRlen]; exact CaseStudies.Ryu.render32_length_le_16 x, hTake⟩ X86.Entails.rfl

theorem fmt32_exit_nat {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64} {s1 s2 : BitVec 64} {buf1 : List (BitVec 8)} {n : Nat} {F : X86.SepProp}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) (hLen : buf1.length = ryuBufferBytes) (hn : n ≤ ryuBufferBytes) (hTake : buf1.take n = render32 x) :
    (F ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf1) ⊢ fmt32Wp runCfg pl ctx tls x p ab 98 [.int .w64 (BitVec.ofNat 64 n)] := by
  have hMod : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; have : ryuBufferBytes = 24 := rfl; omega
  exact fmt32_exit_b98 hBound hLen (by rw [hMod, ← hTake, List.length_take, hLen]; omega) (by rwa [hMod])

theorem fmt32_rot_buf {ab : AllocaId → BitVec 64} {s1 s2 p : BitVec 64} {bs : List (BitVec 8)} {G : X86.SepProp}
    (h : (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full bs) ⊢ G) :
    (X86.ptsTo p .full bs ∗ fmt32RoTables pl ∗ fmt32Spill ab s1 s2) ⊢ G := X86.Entails.trans (by sep_perm) h

section
variable {ab : AllocaId → BitVec 64} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}

private theorem wp_load_slice_framed {w : MemW} {addrVar : VarId} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val} {P F : X86.SepProp}
    (hPull : P ⊢ (X86.ptsTo base dq bs ∗ F)) (hPut : (X86.ptsTo base dq bs ∗ F) ⊢ P)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hBnd : off + w.bytes ≤ bs.length) (hDec : Val.decodeLE w ((bs.drop off).take w.bytes) = v)
    (hCont : P ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (v :: env) k) :
    P ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load w addrVar :: rest) env k := by
  refine X86.Entails.trans hPull (wpOps_load_slice_erased (A := fmt32Arch runCfg pl ctx tls) (base := base) (dq := dq) (bs := bs) (off := off) hAddr hBnd ?_)
  rw [hDec]; exact X86.Entails.trans hPut hCont

private theorem wp_store_buf_slice {w : MemW} {addrVar valVar : VarId} {p : BitVec 64} {bs src : List (BitVec 8)} {off : Nat} {F1 F2 : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 off) (hVal : Val.encodeLE w (envGet env valVar) = src) (hLen : src.length = w.bytes) (hBnd : off + w.bytes ≤ bs.length)
    (hCont : (F1 ∗ F2 ∗ X86.ptsTo p .full (writeSlice bs off src)) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest env k) :
    (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.store w addrVar valVar :: rest) env k := by
  refine X86.Entails.trans (by sep_perm : (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ (X86.ptsTo p .full bs ∗ (F1 ∗ F2)))
    (ProofLib.V4.Tactics.wpOps_store_slice_erased (A := fmt32Arch runCfg pl ctx tls) (w := w) (base := p) (bs := bs) (idx := off) hAddr hBnd ?_)
  rw [hVal, show bs.take off ++ src ++ bs.drop (off + w.bytes) = writeSlice bs off src by simp [writeSlice, hLen]]
  exact X86.Entails.trans (by change (X86.ptsTo p .full _ ∗ (F1 ∗ F2)) ⊢ _; sep_perm) hCont

theorem wp_load_invPow5_hi {addrVar : VarId} {q : Nat} {F : X86.SepProp} (hq : q < 342)
    (hAddr : (envGet env addrVar).as64 = pl.atomAddr invPow5SplitAtomId + BitVec.ofNat 64 (16 * q + 8))
    (hCont : (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w64 (BitVec.ofNat 64 (pow5InvSplit q).2) :: env) k) :
    (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k :=
  wp_load_slice_framed (base := pl.atomAddr invPow5SplitAtomId) (dq := .discarded) (bs := invPow5SplitBytes) (off := 16 * q + 8)
    (F := X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗ F)
    (by unfold fmt32RoTables; sep_perm) (by unfold fmt32RoTables; sep_perm) hAddr (by rw [invPow5SplitBytes_length]; simp [MemW.bytes]; omega)
    (by have h := invPow5Split_readSlice_hi q hq; simp only [AtomSep.Pure.readSlice] at h; simp only [MemW.bytes, h]; exact ProofLib.V4.Tactics.val_decodeLE_w64 _) hCont

theorem wp_load_pow5_hi {addrVar : VarId} {i : Nat} {F : X86.SepProp} (hi : i < 326)
    (hAddr : (envGet env addrVar).as64 = pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i + 8))
    (hCont : (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w64 (BitVec.ofNat 64 (pow5Split i).2) :: env) k) :
    (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k :=
  wp_load_slice_framed (base := pl.atomAddr pow5SplitAtomId) (dq := .discarded) (bs := pow5SplitBytes) (off := 16 * i + 8)
    (F := X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗ X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗ F)
    (by unfold fmt32RoTables; sep_perm) (by unfold fmt32RoTables; sep_perm) hAddr (by rw [pow5SplitBytes_length]; simp [MemW.bytes]; omega)
    (by have h := pow5Split_readSlice_hi i hi; simp only [AtomSep.Pure.readSlice] at h; simp only [MemW.bytes, h]; exact ProofLib.V4.Tactics.val_decodeLE_w64 _) hCont

theorem wp_load_digitTable {addrVar : VarId} {i : Nat} {F : X86.SepProp} (hi : i < 100)
    (hAddr : (envGet env addrVar).as64 = pl.atomAddr digitTableAtomId + BitVec.ofNat 64 (2 * i))
    (hCont : (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w16 (BitVec.ofNat 8 (48 + i % 10) ++ BitVec.ofNat 8 (48 + i / 10)) :: env) k) :
    (fmt32RoTables pl ∗ F) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w16 addrVar :: rest) env k :=
  wp_load_slice_framed (base := pl.atomAddr digitTableAtomId) (dq := .discarded) (bs := digitTableBytes) (off := 2 * i)
    (F := X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗ X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗ F)
    (by unfold fmt32RoTables; sep_perm) (by unfold fmt32RoTables; sep_perm) hAddr (by rw [digitTableBytes_length]; simp [MemW.bytes]; omega)
    (by have h := digitTable_readSlice i hi; simp only [AtomSep.Pure.readSlice] at h; simp only [MemW.bytes, h]
        rw [← CaseStudies.Ryu.Format32Pretty.leBytes16_append_bytes]; exact ProofLib.V4.Tactics.val_decodeLE_w16 _) hCont

theorem wp_store_buf_u8 {addrVar valVar : VarId} {p : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8} {F1 F2 : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 off) (hVal : Val.encodeLE .w8 (envGet env valVar) = [b]) (hLt : off < bs.length)
    (hCont : (F1 ∗ F2 ∗ X86.ptsTo p .full (writeSlice bs off [b])) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest env k) :
    (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.store .w8 addrVar valVar :: rest) env k :=
  wp_store_buf_slice hAddr hVal rfl (by simp [MemW.bytes]; omega) hCont

theorem wp_store_buf_u16 {addrVar valVar : VarId} {p : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b0 b1 : BitVec 8} {F1 F2 : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 off) (hVal : Val.encodeLE .w16 (envGet env valVar) = [b0, b1]) (hBnd : off + 2 ≤ bs.length)
    (hCont : (F1 ∗ F2 ∗ X86.ptsTo p .full (writeSlice bs off [b0, b1])) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest env k) :
    (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.store .w16 addrVar valVar :: rest) env k :=
  wp_store_buf_slice hAddr hVal rfl (by simp [MemW.bytes]; omega) hCont

theorem wp_store_pair {addrVar valVar : VarId} {p : BitVec 64} {bs : List (BitVec 8)} {off i : Nat} {F1 F2 : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 off) (hVal : Val.encodeLE .w16 (envGet env valVar) = CaseStudies.Ryu.Format32Pretty.pr i) (hBnd : off + 2 ≤ bs.length)
    (hCont : (F1 ∗ F2 ∗ X86.ptsTo p .full (writeSlice bs off (CaseStudies.Ryu.Format32Pretty.pr i))) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest env k) :
    (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.store .w16 addrVar valVar :: rest) env k :=
  wp_store_buf_slice hAddr hVal rfl (by simp [MemW.bytes]; omega) hCont

theorem wp_load_buf_u8 {addrVar : VarId} {p : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {F1 F2 : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = p + BitVec.ofNat 64 off) (hLt : off < bs.length)
    (hCont : (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w8 bs[off] :: env) k) :
    (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w8 addrVar :: rest) env k := by
  refine X86.Entails.trans (by sep_perm : (F1 ∗ F2 ∗ X86.ptsTo p .full bs) ⊢ (X86.ptsTo p .full bs ∗ (F1 ∗ F2)))
    (wpOps_load_slice_u8_erased (A := fmt32Arch runCfg pl ctx tls) (base := p) (dq := .full) (bs := bs) (off := off) hAddr hLt ?_)
  exact X86.Entails.trans (by change (X86.ptsTo p .full bs ∗ (F1 ∗ F2)) ⊢ _; sep_perm) hCont

theorem wp_load_spill1 {addrVar : VarId} {s1 s2 : BitVec 64} {F1 F2 : X86.SepProp} (hAddr : (envGet env addrVar).as64 = ab 0 + 8#64)
    (hCont : (F1 ∗ fmt32Spill ab s1 s2 ∗ F2) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w64 s1 :: env) k) :
    (F1 ∗ fmt32Spill ab s1 s2 ∗ F2) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k :=
  wp_load_slice_framed (base := ab 0 + 8#64) (dq := .full) (bs := AsmCore.leBytes64 s1) (off := 0)
    (F := X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 s2) ∗ F1 ∗ F2)
    (by unfold fmt32Spill; sep_perm) (by unfold fmt32Spill; sep_perm) (by simpa using hAddr) (by simp [AsmCore.leBytes64, MemW.bytes])
    (by rw [show ((AsmCore.leBytes64 s1).drop 0).take MemW.w64.bytes = AsmCore.leBytes64 s1 by simp [AsmCore.leBytes64, MemW.bytes]]; exact ProofLib.V4.Tactics.val_decodeLE_w64 s1) hCont

theorem wp_load_spill2 {addrVar : VarId} {s1 s2 : BitVec 64} {F1 F2 : X86.SepProp} (hAddr : (envGet env addrVar).as64 = ab 0 + 16#64)
    (hCont : (F1 ∗ fmt32Spill ab s1 s2 ∗ F2) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (.int .w64 s2 :: env) k) :
    (F1 ∗ fmt32Spill ab s1 s2 ∗ F2) ⊢ wpOps (fmt32Arch runCfg pl ctx tls) .erased (fmt32Env pl ctx tls).toV4 (fmt32Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k :=
  wp_load_slice_framed (base := ab 0 + 16#64) (dq := .full) (bs := AsmCore.leBytes64 s2) (off := 0)
    (F := X86.ptsToUninit (ab 0) 8 ∗ X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 s1) ∗ F1 ∗ F2)
    (by unfold fmt32Spill; sep_perm) (by unfold fmt32Spill; sep_perm) (by simpa using hAddr) (by simp [AsmCore.leBytes64, MemW.bytes])
    (by rw [show ((AsmCore.leBytes64 s2).drop 0).take MemW.w64.bytes = AsmCore.leBytes64 s2 by simp [AsmCore.leBytes64, MemW.bytes]]; exact ProofLib.V4.Tactics.val_decodeLE_w64 s2) hCont

end
end
end

end CaseStudies.Ryu.X86.Format32
