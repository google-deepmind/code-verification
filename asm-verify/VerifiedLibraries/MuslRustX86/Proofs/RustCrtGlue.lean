/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.RustIoGlue
public import VerifiedLibraries.MuslRustX86.Proofs.Getauxval
public import VerifiedLibraries.MuslRustX86.Proofs.IoOracles
public import VerifiedLibraries.MuslRustX86.Proofs.VmOps
public import VerifiedLibraries.MuslRustX86.Proofs.Signals
public import VerifiedLibraries.MuslRustX86.Proofs.Sigaction
public import VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio

import VerifiedLibraries.MuslRustX86.Proofs.VmMmap
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Reusable x86-64 Musl Signal, Auxv, Poll, & VM CRT Adapters (`VerifiedLibraries.MuslRustX86.Proofs.RustCrtGlue`)

Structured-field `FnSpecAt` adapters for `getauxval`, `sigaltstack`, `sigaction`, `signal`,
`poll`, `sysconf`, `mmap`, `mprotect`, `munmap`, and `__errno_location` matching standard
Linux x86-64 ABI layouts for static `x86_64-unknown-linux-musl` executables.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac VaGranularity)
open AsmCore AsmCore.Process _root_.X86 _root_.X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped _root_.X86.SepNotation

/-! ## 1. `stack_t` & Signal Pure Layout Helpers -/

theorem sigaltstack_default_toBytes (sp : BitVec 64) :
    (({} : AsmCore.SigAltStack).toBytes sp) =
      AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes64 0#64 := by
  simp [AsmCore.SigAltStack.toBytes, AsmCore.SigAltStack.flags,
    AsmCore.SigAltStack.autodisarm, AsmCore.SS_DISABLE]
  rfl

theorem sigaltstack_default_len :
    (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes64 0#64).length = 24 := by
  decide

theorem sigaltstack_default_disabled :
    ((AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes64 0#64)[8]'(by decide) &&& 2#8) ≠ 0#8 := by
  decide

theorem word32_uss_flags (ssSp ssSize : BitVec 64) (fl : BitVec 32) (pad4 : List (BitVec 8))
    (_hPad : pad4.length = 4) :
    AsmCore.word32OfBytesLE (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize) 8 = fl := by
  have hDrop : ((AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize).drop 8).take 4 =
      AsmCore.leBytes32 fl := by
    simp [AsmCore.leBytes64, AsmCore.leBytes32]
  have hElem : ∀ i (hi : i < 4),
      (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize).getD (8 + i) 0#8 =
        (AsmCore.leBytes32 fl).getD i 0#8 := by
    intro i hi
    have h1 := congrArg (fun l => l[i]?) hDrop
    simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop] at h1
    simp only [List.getD, h1]
  have hRef := AtomSep.Pure.word32OfBytesLE_leBytes32 fl
  unfold AsmCore.word32OfBytesLE at hRef ⊢
  have h0 := hElem 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, hElem 1 (by decide), hElem 2 (by decide), hElem 3 (by decide)]
  simpa [Nat.zero_add] using hRef

theorem word64_uss_sp (ssSp ssSize : BitVec 64) (fl : BitVec 32) (pad4 : List (BitVec 8)) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize) 0 = ssSp := by
  have h := AtomSep.Pure.word64OfBytesLE_leBytes64 ssSp
  unfold AsmCore.word64OfBytesLE at h ⊢
  simp only [Nat.zero_add, AsmCore.leBytes64, List.cons_append, List.nil_append] at h ⊢
  exact h

theorem word64_uss_size (ssSp ssSize : BitVec 64) (fl : BitVec 32) (pad4 : List (BitVec 8))
    (hPad : pad4.length = 4) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize) 16 = ssSize := by
  have hPrefLen : (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4).length = 16 := by
    simp [AsmCore.leBytes64, AsmCore.leBytes32, hPad]
  have hDrop : (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize).drop 16 =
      AsmCore.leBytes64 ssSize := by
    rw [List.drop_append, List.drop_of_length_le (by omega), hPrefLen, Nat.sub_self,
      List.drop_zero, List.nil_append]
  have hElem : ∀ i (hi : i < 8),
      (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize).getD (16 + i) 0#8 =
        (AsmCore.leBytes64 ssSize).getD i 0#8 := by
    intro i hi
    have h1 := congrArg (fun l => l[i]?) hDrop
    simp only [List.getElem?_drop] at h1
    simp only [List.getD, h1]
  have hRef := AtomSep.Pure.word64OfBytesLE_leBytes64 ssSize
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE at hRef ⊢
  have h0 := hElem 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [show (16 + 4 + 3 : Nat) = 16 + 7 from rfl, show (16 + 4 + 2 : Nat) = 16 + 6 from rfl,
      show (16 + 4 + 1 : Nat) = 16 + 5 from rfl, show (16 + 4 : Nat) = 16 + 4 from rfl,
      h0, hElem 1 (by decide), hElem 2 (by decide), hElem 3 (by decide),
      hElem 4 (by decide), hElem 5 (by decide), hElem 6 (by decide), hElem 7 (by decide)]
  simpa [Nat.zero_add] using hRef

theorem ptsTo_join_uss (uss ssSp ssSize : BitVec 64) (fl : BitVec 32) (pad4 : List (BitVec 8))
    (hPad : pad4.length = 4) :
    (X86.ptsToU64 uss .full ssSp ∗
     X86.ptsToU32 (uss + 8#64) .full fl ∗
     X86.ptsTo (uss + 12#64) .full pad4 ∗
     X86.ptsToU64 (uss + 16#64) .full ssSize) =
    X86.ptsTo uss .full (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4 ++ AsmCore.leBytes64 ssSize) := by
  have h12 : (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl).length = 12 := by
    simp [AsmCore.leBytes64, AsmCore.leBytes32]
  have h16 : (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl ++ pad4).length = 16 := by
    simp [AsmCore.leBytes64, AsmCore.leBytes32, hPad]
  have h1 : X86.ptsTo uss .full (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) =
      (X86.ptsToU64 uss .full ssSp ∗ X86.ptsToU32 (uss + 8#64) .full fl) :=
    X86.ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes32])
  have h2 : X86.ptsTo uss .full ((AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) ++ pad4) =
      (X86.ptsTo uss .full (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) ∗
       X86.ptsTo (uss + 12#64) .full pad4) := by
    have h := X86.ptsTo_append (addr := uss) (q := .full)
      (bs1 := AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) (bs2 := pad4) (by omega)
    rwa [h12] at h
  have h3 : X86.ptsTo uss .full (((AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) ++ pad4) ++ AsmCore.leBytes64 ssSize) =
      (X86.ptsTo uss .full ((AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) ++ pad4) ∗
       X86.ptsToU64 (uss + 16#64) .full ssSize) := by
    have h := X86.ptsTo_append (addr := uss) (q := .full)
      (bs1 := (AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 fl) ++ pad4) (bs2 := AsmCore.leBytes64 ssSize)
      (by rw [h16]; simp [AsmCore.leBytes64])
    rwa [h16] at h
  rw [h3, h2, h1, X86.sepConj_assoc, X86.sepConj_assoc]

theorem validMuslSignum_of_lt32 (n : BitVec 32)
    (h1 : 1 ≤ n.toNat) (h2 : n.toNat < 32)
    (h3 : n ≠ AsmCore.LINUX_SIGABRT) (h4 : n ≠ AsmCore.LINUX_SIGKILL)
    (h5 : n ≠ AsmCore.LINUX_SIGSTOP) : ValidMuslSignum n :=
  ⟨h1, by omega, h3, h4, h5, Or.inl h2⟩

private theorem bv64_add_ofNat_glue (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. `getauxval`, `sigaltstack`, & VM Guard-Page Adapters -/

/-- `getauxval(0x33)` (`AT_MINSIGSTKSZ`) adapter over persistent `LibcPostInitCtx ∗ AuxvMem`. -/
theorem getauxval_minSigStkSz_libc_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (tp auxvPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64)) (secureByte : BitVec 8)
    (hGetauxvalSym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtomId)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hErrnoSym3 : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId)
    (hErrnoDef3 : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hGetauxvalCtx : ctx ⊢ CodeAtomLoaded getauxvalAtom pl)
    (hErrnoCtx : ctx ⊢ CodeAtomLoaded errno_locationAtom pl)
    (hLibcAuxCtx : ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte ∗
      AuxvMem auxvPtr auxvPairs)
    (P : X86.SepProp) (stackNeed : Nat) (hSt : 16 ≤ stackNeed) :
    let minSigStkSz := (auxvLookup 51#64 auxvPairs).getD 0#64
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "getauxval") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = 0x33#64⌝ ∗ (ErrnoOwn tp ∗ P)
              | _ => ⌜False⌝
            post := fun _ rets => ⌜rets = [.int .w64 minSigStkSz]⌝ ∗ (ErrnoOwn tp ∗ P) } } := by
  intro minSigStkSz
  rw [hGetauxvalSym]
  have hBase := (getauxval_fnSpecAt (cfg := pureMemCfg onExit oom onFault)
    (pl := pl) (tp := tp) (auxvPtr := auxvPtr) (key := 51#64) (secureByte := secureByte)
    (pairs := auxvPairs) rfl hLibcDef hErrnoSym3 hErrnoDef3).mono_ctx (ctx' := ctx)
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono hGetauxvalCtx hErrnoCtx))
  refine fnSpecAt_conseq_frame_ctx hBase (fun _ => True) (fun _ => P) rfl rfl rfl hSt
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [getauxvalFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hLibcAux : ctx ⊢
        (X86.ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte] ∗
         X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
         AuxvMem auxvPtr auxvPairs) := by
      refine X86.Entails.trans hLibcAuxCtx ?_
      unfold LibcPostInitCtx
      have hSplit : X86.ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte, 0#8] =
          (X86.ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte] ∗
           X86.ptsTo (pl.symAddr "__libc" + 2#64 + 1#64) .discarded [0#8]) :=
        X86.ptsTo_append (bs1 := [secureByte]) (bs2 := [0#8]) (by simp)
      rw [hSplit]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte] ∗
         X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
         AuxvMem auxvPtr auxvPairs) ∗ _) (X86.sepConj_elim_left _ _)
    refine X86.Entails.trans (X86.sepConj_mono_left _ hLibcAux) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rb.readReg64 .rdi = 51#64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun h51 => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte] ∗
       X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
       AuxvMem auxvPtr auxvPairs ∗ ErrnoOwn tp) ∗ P) ?_
    exact X86.sepConj_mono_left P (X86.pure_sepConj_intro_left h51 X86.Entails.rfl)
  · dsimp only [getauxvalFnSpec, minSigStkSz]
    have hNe23 : (51#64 : BitVec 64) ≠ 23#64 := by decide
    simp only [hNe23, ↓reduceIte]
    cases hLk : auxvLookup 51#64 auxvPairs with
    | some v =>
      dsimp only [Option.getD]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 v]⌝ ∗ ErrnoOwn tp ∗ P) ∗ _) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _)
    | none =>
      dsimp only [Option.getD]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
         TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32 ∗ P) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.Entails.trans ?_ (X86.bupd_intro _))
      refine X86.sepConj_mono_right _ ?_
      unfold ErrnoOwn ErrnoSlot
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsToU32 (tp + 0x34#64) .full 2#32 ∗ (TlsSelfPtr tp ∗ P)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepExists_intro _ 2#32)) ?_
      sep_perm

/-- `sigaltstack(0, uoss)` adapter querying the default disabled `{}` altstack into a zeroed 24-byte
    buffer `uoss`. -/
theorem sigaltstack_query_default_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSigaltSym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtomId)
    (hRetSym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (hSigaltCtx : ctx ⊢ sigaltstackCodeBundle pl)
    (tp uoss : BitVec 64) (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 16 ≤ stackNeed) :
    let oldBs := AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++ AsmCore.leBytes32 0#32 ++ AsmCore.leBytes64 0#64
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: _ =>
                ⌜a0 = 0#64 ∧ a1 = uoss ∧ uoss ≠ 0#64⌝ ∗
                X86.ptsTo uoss .full (List.replicate 24 0#8) ∗
                (X86.sigAltStackOwn {} ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ _ => X86.ptsTo uoss .full oldBs ∗ (X86.sigAltStackOwn {} ∗ Frame) } } := by
  intro oldBs
  rw [hSigaltSym]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sigaltstack_query_uoss_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      uoss {} hRetSym hRetDef).mono_ctx hSigaltCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => Frame)
    rfl rfl rfl hSt (fun _ => ?_) (fun _ _ _ => ?_)
  · dsimp only [sigaltstackQueryUossFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, hNe⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit uoss (List.replicate 24 0#8))) ?_
    simp only [List.length_replicate]
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.sigAltStackOwn {} ∗ X86.ptsToUninit uoss 24) ∗ Frame) ?_
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left ⟨h0, h1, hNe⟩ X86.Entails.rfl)
  · dsimp only [sigaltstackQueryUossFnSpec]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (∃ₛ spAtSys : BitVec 64, X86.ptsTo uoss .full (({} : AsmCore.SigAltStack).toBytes spAtSys)) ∗ _) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun spAtSys => ?_
    rw [sigaltstack_default_toBytes spAtSys]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo uoss .full oldBs ∗ X86.sigAltStackOwn {} ∗ Frame) ∗ _) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _)

/-- `mmap(0, totalLen, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_STACK, -1, 0)` adapter
    allocating an anonymous `allocSz = pageAlignUp reqBytes` region under `.gib64`. -/
theorem mmap_anon_rw_altstack_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlVm : MuslRustX86VmPlacement pl)
    (hMmapSym : pl.symAddr "mmap" = pl.atomAddr mmapAtomId)
    (hVmCtx : ctx ⊢ vmCodeBundle pl)
    (tp totalLen : BitVec 64) (reqBytes : Nat)
    (hTotNat : totalLen.toNat = reqBytes) (hReqPos : 0 < reqBytes)
    (hAllocMax : AsmCore.pageAlignUp reqBytes ≤ VaGranularity.gib64.maxVmaBytes)
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 64 ≤ stackNeed) :
    let allocSz := AsmCore.pageAlignUp reqBytes
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mmap") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 ::
                .int .w64 a3 :: .int .w64 a4 :: .int .w64 a5 :: _ =>
                ⌜a0 = 0#64 ∧ a1 = totalLen ∧ a2 = 3#64 ∧ a3 = 0x20022#64 ∧
                 a4 = 0xffffffff#64 ∧ a5 = 0#64⌝ ∗
                (X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2 ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ mmapPtr : BitVec 64,
                ⌜rets = [.int .w64 mmapPtr] ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗
                (⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 X86.ptsToUninit mmapPtr allocSz ∗ X86.anonRange mmapPtr allocSz ∗
                 X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
                 X86.vmaTokenAt .gib64 mmapPtr allocSz ∗ Frame) } } := by
  intro allocSz
  rw [hMmapSym]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((mmap_anon_rw_vma_fnSpecAt .gib64 (onExit := onExit) (oom := oom) (onFault := onFault)
      reqBytes hPlVm).mono_ctx hVmCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => Frame)
    rfl rfl rfl hSt (fun _ => ?_) (fun _ rb' _ => ?_)
  · dsimp only [mmapAnonRwVmaFnSpecAt, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨_, hLen, hProt, hFlags, _, hOff⟩ => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2) ∗ Frame) ?_
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left
      ⟨by rw [hLen, hTotNat], hReqPos, hAllocMax, by rw [hProt]; decide, Or.inr (by rw [hFlags]; decide), hOff⟩
      X86.Entails.rfl)
  · dsimp only [mmapAnonRwVmaFnSpecAt]
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun base => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 base] ∧
        AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
        base.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRet, hMin, hMod, hLim⟩ => ?_
    have hNeM1 : base ≠ 0xffffffffffffffff#64 := by
      intro hEq; subst hEq
      have : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
      omega
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ base)
    refine X86.pure_sepConj_intro_left ⟨hRet, hNeM1⟩ ?_
    exact X86.pure_sepConj_intro_left ⟨hMin, hMod, hLim⟩ (by sep_perm)

/-- `mprotect(mmapPtr, 4096, PROT_NONE)` adapter splitting a leading 4096-byte guard page out of
    an `allocSz`-byte uninitialized allocation (`4096 ≤ allocSz < 2 ^ 64`). -/
theorem mprotect_guard_page_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlVm : MuslRustX86VmPlacement pl) (hVmCtx : ctx ⊢ vmCodeBundle pl)
    (tp mmapPtr : BitVec 64) (allocSz : Nat)
    (hAllocLo : 4096 ≤ allocSz) (hAllocLt : allocSz < 2 ^ 64)
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 16 ≤ stackNeed)
    (hAnon : Frame ⊢ X86.anonRange mmapPtr allocSz := by sep_cancel) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                ⌜a0 = mmapPtr ∧ a1 = 4096#64 ∧ a2 = 0#64⌝ ∗
                (⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 X86.ptsToUninit mmapPtr allocSz ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ⌜rets = [.int .w64 0#64]⌝ ∗
              (⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
                mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
               X86.protNoneRange mmapPtr 4096 ∗
               X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗ Frame) } } := by
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((mprotect_uninit_to_protNone_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlVm mmapPtr 4096).mono_ctx hVmCtx)
  have hAnon4096 : Frame ⊢ X86.anonRange mmapPtr 4096 := by
    have hSplitA : X86.anonRange mmapPtr allocSz =
        (X86.anonRange mmapPtr 4096 ∗ X86.anonRange (mmapPtr + 4096#64) (allocSz - 4096)) := by
      have := X86.anonRange_add (addr := mmapPtr) (m := 4096) (n := allocSz - 4096) (by omega)
      rwa [show 4096 + (allocSz - 4096) = allocSz by omega] at this
    exact X86.Entails.trans hAnon (by rw [hSplitA]; exact X86.sepConj_elim_left _ _)
  have hDupFrame : Frame ⊢ (X86.anonRange mmapPtr 4096 ∗ Frame) :=
    X86.extract_pers hAnon4096
  refine fnSpecAt_conseq_frame hBase (fun _ => True)
    (fun _ =>
      ⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
        mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗ Frame)
    rfl rfl rfl hSt (fun _ => ?_) (fun _ _ _ => ?_)
  · dsimp only [mprotectUninitToProtNoneFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hMin, hMod, hLim⟩ => ?_
    have hSplit : X86.ptsToUninit mmapPtr allocSz =
        (X86.ptsToUninit mmapPtr 4096 ∗ X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096)) := by
      have := X86.ptsToUninit_add (addr := mmapPtr) (n := 4096) (m := allocSz - 4096) (by omega)
      rwa [show 4096 + (allocSz - 4096) = allocSz by omega] at this
    rw [hSplit]
    refine X86.Entails.trans (X86.sepConj_mono_right _ hDupFrame) ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit mmapPtr 4096 ∗ X86.anonRange mmapPtr 4096) ∗
      (X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗ Frame)) ?_
    have hPa : AsmCore.pageAlignUp 4096 = 4096 := by decide
    refine X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨h0, by rw [h1]; decide, by decide, hMod, by rw [hPa]; omega,
        by rw [h2]; decide⟩ (by rw [hPa]; exact X86.Entails.rfl))
      (X86.pure_sepConj_intro_left ⟨hMin, hMod, hLim⟩ X86.Entails.rfl)
  · dsimp only [mprotectUninitToProtNoneFnSpec]
    have hPa : AsmCore.pageAlignUp 4096 = 4096 := by decide
    rw [hPa]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    sep_cancel

/-- `sigaltstack(uss, 0)` adapter installing `(ssSp, ssFlags = 0, ssSize)` (`2048 ≤ ssSize`)
    from split 4-field `stack_t` storage when the current altstack is default `{}`. -/
theorem sigaltstack_set_fields_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSigaltSym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtomId)
    (hRetSym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (hSigaltCtx : ctx ⊢ sigaltstackCodeBundle pl)
    (tp uss ssSp ssSize : BitVec 64) (pad4 : List (BitVec 8))
    (hSsMin : 2048 ≤ ssSize.toNat)
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 16 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: _ =>
                ⌜a0 = uss ∧ a1 = 0#64 ∧ pad4.length = 4 ∧ uss ≠ 0#64⌝ ∗
                X86.ptsToU64 uss .full ssSp ∗
                X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
                X86.ptsTo (uss + 12#64) .full pad4 ∗
                X86.ptsToU64 (uss + 16#64) .full ssSize ∗
                (X86.sigAltStackOwn {} ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ rets =>
              match rets with
              | [_] =>
                X86.ptsToU64 uss .full ssSp ∗
                X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
                X86.ptsTo (uss + 12#64) .full pad4 ∗
                X86.ptsToU64 (uss + 16#64) .full ssSize ∗
                (X86.sigAltStackOwn { sp := ssSp, size := ssSize, ssFlags := 0#32 } ∗ Frame)
              | _ => ⌜False⌝ } } := by
  rw [hSigaltSym]
  let ussBs := AsmCore.leBytes64 ssSp ++ AsmCore.leBytes32 0#32 ++ pad4 ++ AsmCore.leBytes64 ssSize
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sigaltstack_set_null_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      uss .full ussBs {} hRetSym hRetDef).mono_ctx hSigaltCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => pad4.length = 4) (fun _ => Frame)
    rfl rfl rfl hSt (fun _ => ?_) (fun _ rb' hPad => ?_)
  · dsimp only [sigaltstackSetNullFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, hPad, hNe⟩ => ?_
    have hJoin := ptsTo_join_uss uss ssSp ssSize 0#32 pad4 hPad
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 uss .full ssSp ∗ X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
       X86.ptsTo (uss + 12#64) .full pad4 ∗ X86.ptsToU64 (uss + 16#64) .full ssSize) ∗ _) ?_
    rw [hJoin]
    refine X86.Entails.trans (X86.sepConj_mono_left _ ptsTo_no_wrap) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜uss.toNat + ussBs.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hWrap => ?_
    have hLen24 : ussBs.length = 24 := by
      dsimp only [ussBs]; simp [AsmCore.leBytes64, AsmCore.leBytes32, hPad]
    rw [hLen24] at hWrap
    have hWFl : AsmCore.word32OfBytesLE ussBs 8 = 0#32 := word32_uss_flags _ _ _ _ hPad
    have hWSz : AsmCore.word64OfBytesLE ussBs 16 = ssSize := word64_uss_size _ _ _ _ hPad
    have hMinSz : X86.X86_MINSIGSTKSZ.toNat = 2048 := by decide
    have hValid : ∀ sp : BitVec 64, AtomSep.ValidSigAltStackSetAbi X86.X86_MINSIGSTKSZ.toNat {} sp ussBs := by
      intro sp
      refine ⟨hLen24, ?_, Or.inr ⟨Or.inr ?_, Or.inl ?_⟩⟩
      · unfold AsmCore.SigAltStack.onSigStack
        change (!false && (0#64).ult sp && (sp - 0#64).ule 0#64) = false
        simp [BitVec.ult, BitVec.ule]; omega
      · rw [hWFl]; decide
      · rw [hWSz]; omega
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left hPad ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.sigAltStackOwn {} ∗ X86.ptsTo uss .full ussBs) ∗ Frame) ?_
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left
      ⟨h0, h1, hNe, hLen24, hWrap, by rw [hWFl]; decide, Or.inr (by rw [hWSz]; omega), hValid⟩
      X86.Entails.rfl)
  · dsimp only [sigaltstackSetNullFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hUpd : AtomSep.evalSigAltStackUpdate ussBs = { sp := ssSp, size := ssSize, ssFlags := 0#32 } := by
      unfold AtomSep.evalSigAltStackUpdate
      rw [word32_uss_flags _ _ _ _ hPad, word64_uss_sp, word64_uss_size _ _ _ _ hPad]
      simp [AsmCore.SS_DISABLE, AsmCore.SS_AUTODISARM]
    rw [hUpd, ← ptsTo_join_uss uss ssSp ssSize 0#32 pad4 hPad]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 uss .full ssSp ∗ X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
       X86.ptsTo (uss + 12#64) .full pad4 ∗ X86.ptsToU64 (uss + 16#64) .full ssSize ∗
       X86.sigAltStackOwn { sp := ssSp, size := ssSize, ssFlags := 0#32 } ∗ Frame) ∗ _) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _)

/-- `sigaltstack(uss, 0)` adapter with `SS_DISABLE = 2#32` from split 4-field `stack_t` storage
    (with uninitialized padding at `uss + 12`), discharging disjointness via the owned altstack buffer. -/
theorem sigaltstack_disable_fields_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSigaltSym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtomId)
    (hRetSym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId)
    (hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false)
    (hSigaltCtx : ctx ⊢ sigaltstackCodeBundle pl)
    (tp uss ssSp ssSize : BitVec 64) (bufLen : Nat) (hBufGe : ssSize.toNat ≤ bufLen)
    (hBufLt : bufLen < 2 ^ 64)
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 16 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: _ =>
                ⌜a0 = uss ∧ a1 = 0#64 ∧ uss ≠ 0#64⌝ ∗
                X86.ptsToU64 uss .full 0#64 ∗
                X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
                X86.ptsToUninit (uss + 12#64) 4 ∗
                X86.ptsToU64 (uss + 16#64) .full ssSize ∗
                (X86.sigAltStackOwn { sp := ssSp, size := ssSize, ssFlags := 0#32 } ∗
                 X86.ptsToUninit ssSp bufLen ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU64 uss .full 0#64 ∗
              X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
              X86.ptsToUninit (uss + 12#64) 4 ∗
              X86.ptsToU64 (uss + 16#64) .full ssSize ∗
              (X86.ptsToUninit ssSp bufLen ∗ Frame) } } := by
  let cfg := pureMemCfg onExit oom onFault
  rw [hSigaltSym]
  intro rb retAddr cap hAl hDf hCap
  dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.readReg64 .rdi = uss ∧ rb.readReg64 .rsi = 0#64 ∧ uss ≠ 0#64⌝ ∗
    X86.ptsToUninit (uss + 12#64) 4 ∗
    (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
     X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
     X86.ptsToU64 uss .full 0#64 ∗ X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
     X86.ptsToU64 (uss + 16#64) .full ssSize ∗
     X86.sigAltStackOwn { sp := ssSp, size := ssSize, ssFlags := 0#32 } ∗
     X86.ptsToUninit ssSp bufLen ∗ Frame)) ?_
  refine X86.Reaches.pure_left fun ⟨h0, h1, hNe⟩ => ?_
  refine X86.Reaches.materialize_uninit (uss + 12#64) 4 fun pad4 hPad => ?_
  let ussBs := AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++ pad4 ++ AsmCore.leBytes64 ssSize
  let sas : AsmCore.SigAltStack := { sp := ssSp, size := ssSize, ssFlags := 0#32 }
  have hJoin := ptsTo_join_uss uss 0#64 ssSize 2#32 pad4 hPad
  have hSplitUn : X86.ptsToUninit ssSp bufLen =
      (X86.ptsToUninit ssSp ssSize.toNat ∗
       X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat)) := by
    have := X86.ptsToUninit_add (addr := ssSp) (n := ssSize.toNat) (m := bufLen - ssSize.toNat) (by omega)
    rwa [show ssSize.toNat + (bufLen - ssSize.toNat) = bufLen by omega] at this
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sigaltstack_set_null_disjoint_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      uss .full ussBs sas hRetSym hRetDef).mono_ctx hSigaltCtx)
  have hRun := X86.Reaches.frame
    (X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat) ∗ Frame)
    (hBase rb retAddr cap hAl hDf (by dsimp only [sigaltstackSetNullDisjointFnSpec]; omega))
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.trans hRun fun pc' => ?_)
  · rw [hSplitUn]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 uss .full 0#64 ∗ X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
       X86.ptsTo (uss + 12#64) .full pad4 ∗ X86.ptsToU64 (uss + 16#64) .full ssSize) ∗
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       X86.sigAltStackOwn sas ∗ X86.ptsToUninit sas.sp sas.size.toNat ∗
       X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat) ∗ Frame)) ?_
    rw [hJoin]
    refine X86.Entails.trans (X86.sepConj_mono_left _ ptsTo_no_wrap) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜uss.toNat + ussBs.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hWrap => ?_
    have hLen24 : ussBs.length = 24 := by dsimp only [ussBs]; simp [AsmCore.leBytes64, AsmCore.leBytes32, hPad]
    rw [hLen24] at hWrap
    have hWFl : AsmCore.word32OfBytesLE ussBs 8 = 2#32 := word32_uss_flags _ _ _ _ hPad
    dsimp only [sigaltstackSetNullDisjointFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       (X86.sigAltStackOwn sas ∗ X86.ptsTo uss .full ussBs ∗ X86.ptsToUninit sas.sp sas.size.toNat)) ∗
      (X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat) ∗ Frame)) ?_
    refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_))))))
    exact X86.pure_sepConj_intro_left
      ⟨h0, h1, hNe, hLen24, hWrap, by rw [hWFl]; decide, Or.inl (by rw [hWFl]; decide),
       Or.inl (by rw [hWFl]; decide)⟩ X86.Entails.rfl
  refine X86.Reaches.mono_pre (by
    dsimp only [sigaltstackSetNullDisjointFnSpec]
    sep_perm : _ ⊢
    ⌜pc' = retAddr⌝ ∗
    (∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
      X86.sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗
      X86.ptsTo uss .full ussBs ∗ X86.ptsToUninit sas.sp sas.size.toNat) ∗
    (X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat) ∗ Frame)) ?_
  refine X86.Reaches.pure_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.ptsTo uss .full ussBs ∗ _) ?_
  refine X86.Reaches.pure_left fun hPres => ?_
  rw [← hJoin]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsTo (uss + 12#64) .full pad4 ∗ _) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit (uss + 12#64) pad4)) (X86.bupd_frame_r _ _)) ?_
  rw [hPad]
  refine X86.Reaches.mono_post (fun pc'' => ?_) (X86.Reaches.refl cfg pc' _)
  refine X86.pure_sepConj_elim_left fun hEq => ?_
  rw [hEq]
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [sas]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
     X86.ptsToU64 uss .full 0#64 ∗ X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
     X86.ptsToUninit (uss + 12#64) 4 ∗ X86.ptsToU64 (uss + 16#64) .full ssSize ∗
     ((X86.ptsToUninit ssSp ssSize.toNat ∗
       X86.ptsToUninit (ssSp + BitVec.ofNat 64 ssSize.toNat) (bufLen - ssSize.toNat)) ∗ Frame)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  rw [← hSplitUn]
  exact X86.Entails.rfl

/-- `munmap(mmapPtr, len)` adapter releasing a 4096-byte `PROT_NONE` guard page followed by
    `allocSz - 4096` uninitialized bytes (with `allocSz = pageAlignUp reqBytes`). -/
theorem munmap_guard_and_uninit_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlVm : MuslRustX86VmPlacement pl) (hVmCtx : ctx ⊢ vmCodeBundle pl)
    (tp mmapPtr len : BitVec 64) (reqBytes : Nat)
    (hLenNat : len.toNat = reqBytes) (hReqPos : 0 < reqBytes)
    (hAllocLo : 4096 ≤ AsmCore.pageAlignUp reqBytes)
    (hAllocLt : AsmCore.pageAlignUp reqBytes < 2 ^ 64)
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 32 ≤ stackNeed) :
    let allocSz := AsmCore.pageAlignUp reqBytes
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "munmap") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: _ =>
                ⌜a0 = mmapPtr ∧ a1 = len⌝ ∗
                (⌜mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 X86.protNoneRange mmapPtr 4096 ∗
                 X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗
                 X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
                 X86.vmaTokenAt .gib64 mmapPtr allocSz ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ _ => Frame } } := by
  intro allocSz
  have hReg : X86.MunmapRegion
      (X86.protNoneRange mmapPtr 4096 ∗ X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096))
      mmapPtr allocSz (allocSz - 4096) := by
    have h := X86.MunmapRegion.sep
      (X86.MunmapRegion.protNone mmapPtr 4096 (by decide))
      (X86.MunmapRegion.uninit (mmapPtr + 4096#64) (allocSz - 4096) (by omega))
      (by omega)
    simpa [show 4096 + (allocSz - 4096) = allocSz by omega] using h
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((munmap_vma_exact_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlVm .gib64 mmapPtr reqBytes _ (allocSz - 4096) hReg).mono_ctx hVmCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => Frame)
    rfl rfl rfl (by dsimp only [munmapVmaExactFnSpecAt]; omega) (fun _ => ?_) (fun _ _ _ => ?_)
  · dsimp only [munmapVmaExactFnSpecAt, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hMod, hLim⟩ => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.protNoneRange mmapPtr 4096 ∗ X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096)) ∗
       X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
       X86.vmaTokenAt .gib64 mmapPtr allocSz) ∗ Frame) ?_
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left
      ⟨h0, by rw [h1, hLenNat], hReqPos, hMod, hLim⟩ X86.Entails.rfl)
  · dsimp only [munmapVmaExactFnSpecAt]
    refine X86.Entails.trans (by sep_perm : _ ⊢ Frame ∗ _) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _)

/-! ## 3. `sigaction`, `poll`, `signal`, `sysconf`, & `__errno_location` Adapters -/

/-- `sigaction(signum, NULL, oldBuf)` adapter splitting a 152-byte uninitialized buffer and
    returning the queried `sa_handler` word plus uninitialized remainder fields. -/
theorem sigaction_query_fields_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlSig : MuslRustX86SigactionPlacement pl)
    (hSigactionSym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtomId)
    (hSigCtx : ctx ⊢ sigactionCodeBundle pl)
    (tp signum oldBuf : BitVec 64) (acts : BitVec 32 → AsmCore.SigAction)
    (hSigValid : ValidMuslSignum (signum.truncate 32))
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 192 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                ⌜a0 = signum ∧ a1 = 0#64 ∧ a2 = oldBuf ∧ oldBuf ≠ 0#64⌝ ∗
                X86.ptsToUninit oldBuf 152 ∗ (X86.sigActionsOwn acts ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToU64 oldBuf .full (acts (signum.truncate 32)).handler ∗
              X86.ptsToUninit (oldBuf + 8#64) 128 ∗
              X86.ptsToUninit (oldBuf + 136#64) 4 ∗
              X86.ptsToUninit (oldBuf + 140#64) 12 ∗ (X86.sigActionsOwn acts ∗ Frame) } } := by
  rw [hSigactionSym]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sigaction_query_old_own_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlSig oldBuf acts).mono_ctx hSigCtx)
  refine fnSpecAt_conseq_frame hBase (fun rb => rb.readReg64 .rdi = signum)
    (fun _ => X86.ptsToUninit (oldBuf + 16#64) 120 ∗ X86.ptsToUninit (oldBuf + 140#64) 12 ∗ Frame)
    rfl rfl rfl (by dsimp only [libcSigactionQueryOldOwnUninitFnSpec]; omega)
    (fun rb => ?_) (fun rb _ hRdi => ?_)
  · dsimp only [libcSigactionQueryOldOwnUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hNe⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ ptsToUninit_no_wrap) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜oldBuf.toNat + 152 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hWrap => ?_
    have hS1 : X86.ptsToUninit oldBuf 152 = (X86.ptsToUninit oldBuf 16 ∗ X86.ptsToUninit (oldBuf + 16#64) 136) :=
      X86.ptsToUninit_add (addr := oldBuf) (n := 16) (m := 136) (by decide)
    have hS2 : X86.ptsToUninit (oldBuf + 16#64) 136 =
        (X86.ptsToUninit (oldBuf + 16#64) 120 ∗ X86.ptsToUninit (oldBuf + 136#64) 16) := by
      have := X86.ptsToUninit_add (addr := oldBuf + 16#64) (n := 120) (m := 16) (by decide)
      rwa [bv64_add_ofNat_glue] at this
    have hS3 : X86.ptsToUninit (oldBuf + 136#64) 16 =
        (X86.ptsToUninit (oldBuf + 136#64) 4 ∗ X86.ptsToUninit (oldBuf + 140#64) 12) := by
      have := X86.ptsToUninit_add (addr := oldBuf + 136#64) (n := 4) (m := 12) (by decide)
      rwa [bv64_add_ofNat_glue] at this
    rw [hS1, hS2, hS3]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left h0 ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.sigActionsOwn acts ∗ X86.ptsToUninit oldBuf 16 ∗ X86.ptsToUninit (oldBuf + 0x88#64) 4) ∗
      (X86.ptsToUninit (oldBuf + 16#64) 120 ∗ X86.ptsToUninit (oldBuf + 140#64) 12 ∗ Frame)) ?_
    exact X86.sepConj_mono_left _
      (X86.pure_sepConj_intro_left ⟨by rw [h0]; exact hSigValid, h1, h2, hNe, hWrap⟩ X86.Entails.rfl)
  · dsimp only [libcSigactionQueryOldOwnUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    rw [hRdi]
    have hApp : X86.ptsTo oldBuf .full
        (AsmCore.leBytes64 (acts (signum.truncate 32)).handler ++
         AsmCore.leBytes64 (acts (signum.truncate 32)).mask) =
        (X86.ptsToU64 oldBuf .full (acts (signum.truncate 32)).handler ∗
         X86.ptsTo (oldBuf + 8#64) .full (AsmCore.leBytes64 (acts (signum.truncate 32)).mask)) :=
      X86.ptsTo_append (by simp [AsmCore.leBytes64])
    rw [hApp]
    have hDem1 : X86.ptsTo (oldBuf + 8#64) .full (AsmCore.leBytes64 (acts (signum.truncate 32)).mask) ⊢
        |==> X86.ptsToUninit (oldBuf + 8#64) 8 := by
      simpa [AsmCore.leBytes64] using
        X86.ptsTo_to_uninit (oldBuf + 8#64) (AsmCore.leBytes64 (acts (signum.truncate 32)).mask)
    have hDem2 : X86.ptsTo (oldBuf + 0x88#64) .full (AsmCore.leBytes32 ((acts (signum.truncate 32)).flags.truncate 32)) ⊢
        |==> X86.ptsToUninit (oldBuf + 136#64) 4 := by
      simpa [AsmCore.leBytes32] using
        X86.ptsTo_to_uninit (oldBuf + 0x88#64) (AsmCore.leBytes32 ((acts (signum.truncate 32)).flags.truncate 32))
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (oldBuf + 8#64) .full (AsmCore.leBytes64 (acts (signum.truncate 32)).mask) ∗
       X86.ptsTo (oldBuf + 0x88#64) .full (AsmCore.leBytes32 ((acts (signum.truncate 32)).flags.truncate 32))) ∗
      (X86.ptsToU64 oldBuf .full (acts (signum.truncate 32)).handler ∗
       X86.ptsToUninit (oldBuf + 16#64) 120 ∗ X86.ptsToUninit (oldBuf + 140#64) 12 ∗
       X86.sigActionsOwn acts ∗ Frame) ∗ _) ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepConj_mono hDem1 hDem2) (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have hJoin128 : (X86.ptsToUninit (oldBuf + 8#64) 8 ∗ X86.ptsToUninit (oldBuf + 16#64) 120) =
        X86.ptsToUninit (oldBuf + 8#64) 128 := by
      have := (X86.ptsToUninit_add (addr := oldBuf + 8#64) (n := 8) (m := 120) (by decide)).symm
      rwa [bv64_add_ofNat_glue] at this
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 oldBuf .full (acts (signum.truncate 32)).handler ∗
       (X86.ptsToUninit (oldBuf + 8#64) 8 ∗ X86.ptsToUninit (oldBuf + 16#64) 120) ∗
       X86.ptsToUninit (oldBuf + 136#64) 4 ∗ X86.ptsToUninit (oldBuf + 140#64) 12 ∗
       X86.sigActionsOwn acts ∗ Frame) ∗ _) ?_
    rw [hJoin128]
    exact X86.sepConj_elim_left _ _

/-- `sigaction(signum, actBuf, NULL)` adapter installing a `SA_SIGINFO | SA_ONSTACK` (`0x8000004`)
    handler for `SIGSEGV` (`0xb`) or `SIGBUS` (`0x7`) from split 4-field `sigaction` storage,
    demoting the 152-byte buffer back to `ptsToUninit` on exit. -/
theorem sigaction_install_fields_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlSig : MuslRustX86SigactionPlacement pl)
    (hSigactionSym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtomId)
    (hSigCtx : ctx ⊢ sigactionCodeBundle pl)
    (hThreadedCtx : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8])
    (tp signum actBuf handlerAddr : BitVec 64)
    (hSig : signum = 0xb#64 ∨ signum = 0x7#64)
    (PActs : (BitVec 32 → AsmCore.SigAction) → Prop)
    (hPActsPres : ∀ acts newSa, PActs acts → PActs (AtomSep.updateSigActions acts (signum.truncate 32) newSa))
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 192 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                ⌜a0 = signum ∧ a1 = actBuf ∧ a2 = 0#64 ∧ actBuf ≠ 0#64⌝ ∗
                X86.ptsToU64 actBuf .full handlerAddr ∗
                X86.ptsToUninit (actBuf + 8#64) 128 ∗
                X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32 ∗
                X86.ptsToUninit (actBuf + 140#64) 12 ∗
                ((∃ₛ acts, ⌜PActs acts⌝ ∗ X86.sigActionsOwn acts) ∗
                 X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsToUninit actBuf 152 ∗
              ((∃ₛ acts, ⌜PActs acts⌝ ∗ X86.sigActionsOwn acts) ∗
               X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame) } } := by
  let cfg := pureMemCfg onExit oom onFault
  rw [hSigactionSym]
  intro rb retAddr cap hAl hDf hCap
  dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.readReg64 .rdi = signum ∧ rb.readReg64 .rsi = actBuf ∧ rb.readReg64 .rdx = 0#64 ∧ actBuf ≠ 0#64⌝ ∗
    X86.ptsToUninit (actBuf + 8#64) 128 ∗
    X86.ptsToUninit (actBuf + 140#64) 12 ∗
    (∃ₛ acts, ⌜PActs acts⌝ ∗ X86.sigActionsOwn acts) ∗
    (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
     X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
     X86.ptsToU64 actBuf .full handlerAddr ∗ X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32 ∗
     X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame)) ?_
  refine X86.Reaches.pure_left fun ⟨h0, h1, h2, hNe⟩ => ?_
  refine X86.Reaches.materialize_uninit (actBuf + 8#64) 128 fun bMask hMask => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit (actBuf + 140#64) 12 ∗ _) ?_
  refine X86.Reaches.materialize_uninit (actBuf + 140#64) 12 fun bTail hTail => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (∃ₛ acts, ⌜PActs acts⌝ ∗ X86.sigActionsOwn acts) ∗ _) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun acts => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜PActs acts⌝ ∗ _) ?_
  refine X86.Reaches.pure_left fun hPA => ?_
  let actBs := AsmCore.leBytes64 handlerAddr ++ bMask ++ AsmCore.leBytes32 0x8000004#32 ++ bTail
  have hLenAct : actBs.length = 152 := by
    dsimp only [actBs]; simp [AsmCore.leBytes64, AsmCore.leBytes32, hMask, hTail]
  have hJoinAct :
      (X86.ptsToU64 actBuf .full handlerAddr ∗ X86.ptsTo (actBuf + 8#64) .full bMask ∗
       X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32 ∗ X86.ptsTo (actBuf + 140#64) .full bTail) =
      X86.ptsTo actBuf .full actBs := by
    have h136 : (AsmCore.leBytes64 handlerAddr ++ bMask).length = 136 := by simp [AsmCore.leBytes64, hMask]
    have h140 : ((AsmCore.leBytes64 handlerAddr ++ bMask) ++ AsmCore.leBytes32 0x8000004#32).length = 140 := by
      simp [AsmCore.leBytes64, AsmCore.leBytes32, hMask]
    have ha1 : X86.ptsTo actBuf .full (AsmCore.leBytes64 handlerAddr ++ bMask) =
        (X86.ptsToU64 actBuf .full handlerAddr ∗ X86.ptsTo (actBuf + 8#64) .full bMask) :=
      X86.ptsTo_append (by simp [AsmCore.leBytes64, hMask])
    have ha2 : X86.ptsTo actBuf .full ((AsmCore.leBytes64 handlerAddr ++ bMask) ++ AsmCore.leBytes32 0x8000004#32) =
        (X86.ptsTo actBuf .full (AsmCore.leBytes64 handlerAddr ++ bMask) ∗
         X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32) := by
      have h := X86.ptsTo_append (addr := actBuf) (q := .full)
        (bs1 := AsmCore.leBytes64 handlerAddr ++ bMask) (bs2 := AsmCore.leBytes32 0x8000004#32)
        (by simp [AsmCore.leBytes32, h136])
      rwa [h136] at h
    have ha3 : X86.ptsTo actBuf .full (((AsmCore.leBytes64 handlerAddr ++ bMask) ++ AsmCore.leBytes32 0x8000004#32) ++ bTail) =
        (X86.ptsTo actBuf .full ((AsmCore.leBytes64 handlerAddr ++ bMask) ++ AsmCore.leBytes32 0x8000004#32) ∗
         X86.ptsTo (actBuf + 140#64) .full bTail) := by
      have h := X86.ptsTo_append (addr := actBuf) (q := .full)
        (bs1 := (AsmCore.leBytes64 handlerAddr ++ bMask) ++ AsmCore.leBytes32 0x8000004#32) (bs2 := bTail)
        (by omega)
      rwa [h140] at h
    rw [ha3, ha2, ha1, X86.sepConj_assoc, X86.sepConj_assoc]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sigaction_set_null_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlSig .discarded .full 0#8 acts actBuf actBs).mono_ctx hSigCtx)
  have hRun := X86.Reaches.frame Frame
    (hBase rb retAddr cap hAl hDf (by dsimp only [libcSigactionSetNullFnSpec]; omega))
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.trans hRun fun pc' => ?_)
  · refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 actBuf .full handlerAddr ∗ X86.ptsTo (actBuf + 8#64) .full bMask ∗
       X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32 ∗ X86.ptsTo (actBuf + 140#64) .full bTail) ∗
      ctx ∗
      (tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       X86.sigActionsOwn acts ∗ X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame)) ?_
    rw [hJoinAct]
    refine X86.Entails.trans (X86.sepConj_mono ptsTo_no_wrap
      (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_right _ hThreadedCtx)))) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜actBuf.toNat + actBs.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hWrap => ?_
    rw [hLenAct] at hWrap
    have hVal : ValidMuslSigactionSet ((rb.readReg64 .rdi).truncate 32) actBs := by
      rw [h0]
      rcases hSig with rfl | rfl
      · exact ⟨hLenAct, validMuslSignum_of_lt32 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hLenAct, validMuslSignum_of_lt32 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          Or.inr (Or.inr (Or.inr rfl))⟩
    dsimp only [libcSigactionSetNullFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       (X86.sigActionsOwn acts ∗ X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗ X86.ptsTo actBuf .full actBs)) ∗ Frame) ?_
    refine X86.sepConj_mono_left Frame (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_))))))
    exact X86.pure_sepConj_intro_left ⟨h1, hNe, hWrap, h2, hVal⟩ X86.Entails.rfl
  refine X86.Reaches.mono_pre (by
    dsimp only [libcSigactionSetNullFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    sep_perm : _ ⊢
    ⌜pc' = retAddr⌝ ∗
    (∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0#64]⌝ ∗
      (∃ₛ newSa : AsmCore.SigAction,
        X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa)) ∗
      X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
      X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗ X86.ptsTo actBuf .full actBs) ∗ Frame) ?_
  refine X86.Reaches.pure_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.ptsTo actBuf .full actBs ∗ _) ?_
  refine X86.Reaches.pure_left fun hPres => ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit actBuf actBs)) (X86.bupd_frame_r _ _)) ?_
  rw [hLenAct]
  refine X86.Reaches.mono_post (fun pc'' => ?_) (X86.Reaches.refl cfg pc' _)
  refine X86.pure_sepConj_elim_left fun hEq => ?_
  rw [hEq]
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
     X86.ptsToUninit actBuf 152 ∗
     (∃ₛ newSa : AsmCore.SigAction,
       X86.sigActionsOwn (AtomSep.updateSigActions acts ((rb.readReg64 .rdi).truncate 32) newSa)) ∗
     X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))
  refine X86.sepExists_elim fun newSa => ?_
  rw [h0]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (AtomSep.updateSigActions acts (signum.truncate 32) newSa))
  exact X86.pure_sepConj_intro_left (hPActsPres acts newSa hPA) X86.Entails.rfl

/-- `poll(fdsAddr, 3, 0)` adapter over split `{fd=0}` + 16-byte `{fd=1; fd=2}` pollfd array. -/
theorem poll_stdio_split8_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlPoll : MuslRustX86PollSyscallPlacement pl)
    (hPollCtx : ctx ⊢ pollSyscallCodeBundle pl)
    (tp fdsAddr : BitVec 64) (tailBytes : List (BitVec 8))
    (hTail : tailBytes = [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
                          2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8])
    (stdinBs stdoutBs stderrBs : List (BitVec 8))
    (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 64 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                ⌜a0 = fdsAddr ∧ a1 = 3#64 ∧ a2 = 0#64⌝ ∗
                X86.ptsToU64 fdsAddr .full 0#64 ∗
                X86.ptsTo (fdsAddr + 8#64) .full tailBytes ∗
                (X86.stdinOwn stdinBs ∗ X86.stdoutOwn stdoutBs ∗ X86.stderrOwn stderrBs ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ rets =>
              match rets with
              | [.int .w64 r0] =>
                ⌜r0.truncate 32 = 0#32 ∧ (0#32 : BitVec 32) ≠ 0xffffffff#32 ∧
                 (0#8 &&& 0x20#8) = 0#8 ∧ (0#8 &&& 0x20#8) = 0#8 ∧ (0#8 &&& 0x20#8) = 0#8⌝ ∗
                X86.ptsTo fdsAddr .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                X86.ptsTo (fdsAddr + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                X86.ptsTo (fdsAddr + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                (X86.stdinOwn stdinBs ∗ X86.stdoutOwn stdoutBs ∗ X86.stderrOwn stderrBs ∗ Frame)
              | _ => ⌜False⌝ } } := by
  subst hTail
  let ufdsBs := AsmCore.leBytes64 0#64 ++
    [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((poll_stdio_streams_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlPoll fdsAddr 3 ufdsBs stdinBs stdoutBs stderrBs).mono_ctx hPollCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => Frame)
    rfl rfl rfl (by dsimp only [pollStdioStreamsFnSpec]; omega)
    (fun _ => ?_) (fun _ rb' _ => ?_)
  · dsimp only [pollStdioStreamsFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    have hJoin : (X86.ptsToU64 fdsAddr .full 0#64 ∗
        X86.ptsTo (fdsAddr + 8#64) .full
          [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) =
        X86.ptsTo fdsAddr .full ufdsBs :=
      (X86.ptsTo_append (by decide)).symm
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU64 fdsAddr .full 0#64 ∗
       X86.ptsTo (fdsAddr + 8#64) .full
         [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗ _) ?_
    rw [hJoin]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo fdsAddr .full ufdsBs ∗ X86.stdinOwn stdinBs ∗ X86.stdoutOwn stdoutBs ∗ X86.stderrOwn stderrBs) ∗ Frame) ?_
    have hValidPoll : AtomSep.ValidPpollStdioBuf 3 ufdsBs := by
      refine ⟨by decide, fun i hi => ?_⟩
      match i, hi with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | _ + 3, h => omega
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left
      ⟨h0, by rw [h1]; decide, by decide, by decide, by rw [h2]; decide, hValidPoll⟩ X86.Entails.rfl)
  · dsimp only [pollStdioStreamsFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    have hClr : AtomSep.ppollClearRevents ufdsBs =
        ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
         [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ++
        [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
    rw [hClr, X86.ptsTo_append (by decide), X86.ptsTo_append (by decide)]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜[Val.int W.w64 (rb'.readReg64 .rax)] = [Val.int W.w64 0#64]⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRet => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    exact X86.pure_sepConj_intro_left ⟨by rw [hRet]; decide, by decide, by decide, by decide, by decide⟩ (by sep_perm)

/-- `signal(13, 1)` (`SIGPIPE`, `SIG_IGN`) adapter over initial default signal handlers. -/
theorem signal_sigpipe_ign_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hPlSig : MuslRustX86SigactionPlacement pl)
    (hSignalSym : pl.symAddr "signal" = pl.atomAddr sysv_signalAtomId)
    (hSysvSigCtx : ctx ⊢ sysvSignalCodeBundle pl)
    (hThreadedCtx : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8])
    (tp : BitVec 64) (Frame : X86.SepProp) (stackNeed : Nat) (hSt : 544 ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "signal") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: _ =>
                ⌜a0 = 0xd#64 ∧ a1 = 1#64⌝ ∗
                (X86.sigActionsOwn (fun _ => {}) ∗ X86.sigMaskOwn 0#64 ∗
                 X86.sigPendingOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame)
              | _ => ⌜False⌝
            post := fun _ rets =>
              match rets with
              | [.int .w64 r0] =>
                ⌜r0 ≠ 0xffffffffffffffff#64⌝ ∗
                ((∃ₛ newSa : AsmCore.SigAction,
                    X86.sigActionsOwn (AtomSep.updateSigActions (fun _ => {}) 13#32 newSa)) ∗
                 X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame)
              | _ => ⌜False⌝ } } := by
  rw [hSignalSym]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((signal_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      hPlSig .discarded 0#8 (fun _ => {})).mono_ctx hSysvSigCtx)
  refine fnSpecAt_conseq_frame_ctx hBase (fun rb => rb.readReg64 .rdi = 13#64) (fun _ => Frame)
    rfl rfl rfl (by dsimp only [signalFnSpec]; omega) (fun rb => ?_) (fun rb rb' h13 => ?_)
  · dsimp only [signalFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (X86.sepConj_mono_left _ hThreadedCtx) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rb.readReg64 .rdi = 13#64 ∧ rb.readReg64 .rsi = 1#64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left h0 ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.sigActionsOwn (fun _ => {}) ∗ X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8]) ∗ Frame) ∗ X86.sigPendingOwn 0#64) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact X86.sepConj_mono_left Frame (X86.pure_sepConj_intro_left
      ⟨by rw [h0]; exact validMuslSignum_of_lt32 _ (by decide) (by decide) (by decide) (by decide) (by decide),
       Or.inr (Or.inl h1)⟩ X86.Entails.rfl)
  · dsimp only [signalFnSpec, readCallConvArgs, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    rw [h13]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜[Val.int W.w64 (rb'.readReg64 .rax)] = [Val.int W.w64 0#64]⌝ ∗
      ((∃ₛ newSa : AsmCore.SigAction, X86.sigActionsOwn (AtomSep.updateSigActions (fun _ => {}) 13#32 newSa)) ∗
       X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ Frame) ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRet => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.Entails.trans ?_ (X86.bupd_intro _))
    exact X86.pure_sepConj_intro_left (by rw [hRet]; decide) X86.Entails.rfl

/-- `sysconf(0x1e)` (`_SC_PAGESIZE`) framed adapter returning `4096#64` with TLS. -/
theorem sysconf_pagesize_framed_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSysconfSym : pl.symAddr "sysconf" = pl.atomAddr sysconfAtomId)
    (hSysconfCtx : ctx ⊢ sysconfCodeBundle pl)
    (tp : BitVec 64) (P : X86.SepProp) (stackNeed : Nat) (hSt : sysconfPagesizeFnSpec.stackNeed ≤ stackNeed) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sysconf") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = 0x1e#64⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ rets => ⌜rets = [.int .w64 4096#64]⌝ ∗ P } } := by
  rw [hSysconfSym]
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((sysconf_pagesize_fnSpecAt (cfg := pureMemCfg onExit oom onFault) (pl := pl) rfl).mono_ctx hSysconfCtx)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => P) rfl rfl rfl hSt
    (fun rb => by
      dsimp only [sysconfPagesizeFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.pure_sepConj_elim_left fun h30 => X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.pure_sepConj_intro_left trivial ?_
      exact X86.pure_sepConj_intro_left (by rw [h30]; decide) X86.Entails.rfl)
    (fun _ _ _ => by
      dsimp only [sysconfPagesizeFnSpec]
      exact X86.Entails.trans (by sep_perm) (X86.bupd_intro _))

/-- `__errno_location()` framed adapter returning `tp + 0x34#64` using persistent `TlsSelfPtr tp` in `ctx`. -/
theorem errno_location_framed_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hErrnoSym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId)
    (hErrnoCtx : ctx ⊢ CodeAtomLoaded errno_locationAtom pl)
    (tp : BitVec 64) (hSelfCtx : ctx ⊢ TlsSelfPtr tp)
    (P : X86.SepProp) (stackNeed : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__errno_location") ctx
      { cc := sysv6Cc
        stackNeed := stackNeed
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun _ => P
            post := fun _ rets => ⌜rets = [.int .w64 (tp + 0x34#64)]⌝ ∗ P } } := by
  rw [hErrnoSym]
  have hBase := (errno_location_fnSpecAt (cfg := pureMemCfg onExit oom onFault)
    (pl := pl) (tp := tp) rfl).mono_ctx hErrnoCtx
  refine fnSpecAt_conseq_frame_ctx hBase (fun _ => True) (fun _ => P) rfl rfl rfl (Nat.zero_le _)
    (fun _ => by
      dsimp only [errnoLocationFnSpec]
      refine X86.Entails.trans (X86.sepConj_mono_left _ hSelfCtx) ?_
      exact X86.Entails.trans (X86.pure_sepConj_intro_left trivial X86.Entails.rfl) (X86.bupd_intro _))
    (fun _ rb' _ => by
      dsimp only [errnoLocationFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 (tp + 0x34#64)]⌝ ∗ P) ∗ _) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.bupd_intro _))

end VerifiedLibraries.MuslRustX86

end
