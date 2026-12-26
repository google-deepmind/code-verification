/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.Cert
public import ProofLib.X86.Program.Tiers

/-!
# End-to-End Lowering Certificate Tests (`ProofLib.X86.Testing.LoweringCertTests`)

- **Layer / Role**: Untrusted verification test suite (`ProofLib.X86.Testing:Proof`, pure x86-64
  stack with zero Iris imports).
- **Coverage**:
  1. **Non-relocated cyclic x86-64 loop `CodeAtom`** (`sumLoop(rdi, rsi) → rax`): kernel-checked
     `checkX86AtomCert ... = true` (`by cases lm <;> decide +kernel`) and sharded
     `checkX86AtomCertShard` → `x86LowerCert_of_check` / `x86LowerCert_of_shards` →
     `X86ProgLinked` → `ABI.FnSpecAt` → `X86.ExecAt`, uniformly over `lm : LeakModel` and
     `tls : Option (BitVec 64)`;
  2. **`R_X86_64_PLT32` direct `call rel32` `CodeAtom`** over abstract `pl : LinkPlacement`:
     `sub rsp, 8; call callee; add rax, 1; add rsp, 8; ret` checked by `decide +kernel` →
     `x86LowerCert_of_check` → `X86ProgLinked` → `ABI.FnSpecAt`;
  3. **`R_X86_64_PC32` RIP-relative `lea` `CodeAtom`** over abstract `pl : LinkPlacement`:
     `lea rax, [rip + global_data]; ret` checked by `decide +kernel` →
     `x86LowerCert_of_check` → `X86ProgLinked` → `ABI.FnSpecAt`;
  4. **Frame-pointer + local stack `alloca` + callee-saved preservation across calls**:
     `push rbp; mov rbp, rsp; push rbx; sub rsp, 24; mov rbx, rdi; lea rdi, [rbp - 32]; call callee; add rax, rbx; add rsp, 24; pop rbx; pop rbp; ret`
     checked by `decide +kernel` → `x86LowerCert_of_check`;
  5. **8-bit/32-bit ALU, SIB `movzbl`/`movb`/`leal`, `ja` branch, and void `ret` (`.undef`)**:
     checked by `decide +kernel` → `x86LowerCert_of_check`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.LoweringCertTests

open _root_.X86 (Reg64 X86Regs)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 (X86Loc x86V4Arch x86CallConvTable ccSysv2 ccSysv6 mkX86Cc
  alu64ArithOps alu64ImmArithOps testReg64Reg64Ops baseDispOps
  incReg64Ops neg64Ops sseStore128UnalignedOps
  rawPxor rawSsePaddq rawSsePshufd rawSsePslld rawTruncV128To64 rawZext64ToV128)
open ProofLib.X86.ABI (FnSpec FnSpecAt SysvPreserved tlsRes readCallConvArgs readCallConvRets)
open ProofLib.X86.Program (X86EnvCtx X86LowerCert X86ProgLinked
  x86ProgLinked_single fnSpec_of_wpProgCall)
open ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

abbrev sysv2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]

private theorem lookup_ccSysv2 : x86CallConvTable.lookup ccSysv2 = some sysv2Cc := rfl

/-! ## 1. Non-Relocated Cyclic Loop `CodeAtom` (`sumLoop`) → `ABI.FnSpecAt` → `X86.ExecAt` -/

/-- Pure reference function for `sumLoop(acc, n) = acc + n + (n-1) + ... + 1` (mod `2^64`). -/
@[expose] def sumDown (acc : BitVec 64) : Nat → BitVec 64
  | 0 => acc
  | n + 1 => sumDown (acc + BitVec.ofNat 64 (n + 1)) n

/-- Concrete x86-64 machine code for `sumLoop(rdi = acc, rsi = n) -> rax`:
    - `0x00`: `48 85 F6` (`test rsi, rsi`)
    - `0x03`: `74 09` (`je +9` → `0x0E`)
    - `0x05`: `48 01 F7` (`add rdi, rsi`)
    - `0x08`: `48 83 EE 01` (`sub rsi, 1`)
    - `0x0C`: `EB F2` (`jmp -14` → `0x00`)
    - `0x0E`: `48 89 F8` (`mov rax, rdi`)
    - `0x11`: `C3` (`ret`) -/
@[expose] def sumLoopAtom : CodeAtom where
  id := ⟨"test.o", 10⟩
  debugName := "sum_loop"
  bytes :=
    [ 0x48#8, 0x85#8, 0xF6#8,
      0x74#8, 0x09#8,
      0x48#8, 0x01#8, 0xF7#8,
      0x48#8, 0x83#8, 0xEE#8, 0x01#8,
      0xEB#8, 0xF2#8,
      0x48#8, 0x89#8, 0xF8#8,
      0xC3#8 ]
  align := 16
  relocs := []

@[expose] def sumLoopMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns := [[0x48#8, 0x85#8, 0xF6#8], [0x74#8, 0x09#8]]
        staticPcs := [0x00#64, 0x03#64] }
    , { addr := 0x05#64
        insns := [[0x48#8, 0x01#8, 0xF7#8], [0x48#8, 0x83#8, 0xEE#8, 0x01#8], [0xEB#8, 0xF2#8]]
        staticPcs := [0x05#64, 0x08#64, 0x0C#64] }
    , { addr := 0x0E#64
        insns := [[0x48#8, 0x89#8, 0xF8#8], [0xC3#8]]
        staticPcs := [0x0E#64, 0x11#64] } ]

@[expose] def sumLoopL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := testReg64Reg64Ops 0 0
        term := .condBr 5 2 [10] 1 [10, 9] }
    , { params := [.int .w64, .int .w64]
        ops := alu64ArithOps .add .addU .addS 1 0 ++ alu64ImmArithOps .sub .subU .subS 8 1#64
        term := .br 0 [16, 7] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

@[expose] def sumLoopL2Fn : V4Fn :=
  raiseFn .erased sumLoopL1Fn {}

@[expose] def sumLoopCert : X86AtomCert where
  atom := sumLoopAtom
  l1Fn := sumLoopL1Fn
  l2Fn := sumLoopL2Fn
  l2Hints := {}
  callees := []
  dataRefs := []
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv2
  machCfg := sumLoopMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi], [.gpr .rdi, .gpr .rsi], [.gpr .rdi]]
  blkFrames := [{}, {}, {}]

/-- Kernel-checked whole-certificate verification across both `.erased` and `.traced`. -/
theorem sumLoopCert_ok (lm : LeakModel) : checkX86AtomCert sumLoopCert lm = true := by
  cases lm <;> decide +kernel

/-- Sharded certificate verification (`[0, 2)` and `[2, 1)` shards) via `x86LowerCert_of_shards`. -/
theorem sumLoopCert_shards_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded sumLoopAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr sumLoopAtom.id) ctx envCtx sysv2Cc 0 lm tls sumLoopCert.toMidFn := by
  have hHdr : checkX86AtomCertHeader sumLoopCert lm = true := by cases lm <;> decide +kernel
  have hS0 : checkX86AtomCertShard sumLoopCert lm 0 2 = true := by cases lm <;> decide +kernel
  have hS1 : checkX86AtomCertShard sumLoopCert lm 2 1 = true := by cases lm <;> decide +kernel
  have hB0 := l0L1Slice_ok (x86AtomCheckData sumLoopCert lm) sumLoopMachCfg sumLoopL1Fn 0 2 hS0
  have hB1 := l0L1Slice_ok (x86AtomCheckData sumLoopCert lm) sumLoopMachCfg sumLoopL1Fn 2 1 hS1
  have hBlocks : L0L1BlocksOk (x86AtomCheckData sumLoopCert lm) sumLoopMachCfg sumLoopL1Fn := by
    have hCat := ListForall2.append_zipIdx 2 hB0 hB1 rfl
    unfold L0L1BlocksOk
    simpa [sumLoopMachCfg, sumLoopL1Fn] using hCat
  exact x86LowerCert_of_shards lookup_ccSysv2 hHdr hBlocks
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

@[expose] def sumLoopSpec (acc n : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args => ⌜args = [.int .w64 acc, .int .w64 n]⌝
  post := fun _ rets => ⌜rets = [.int .w64 (sumDown acc n.toNat)]⌝

/-- End-to-end machine-code proof for `sumLoop`:
    `checkX86AtomCert` (`decide +kernel`) → `x86LowerCert_of_check` → `X86ProgLinked` →
    `ABI.FnSpecAt` (uniform across `tls : Option (BitVec 64)` and abstract `pl`). -/
theorem test_sumLoop_fnSpecAt
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} (acc n : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    let env : X86EnvCtx :=
      { symAddr := fun _ => pl.atomAddr sumLoopAtom.id
        calls := fun _ _ _ => False
        callsInd := fun _ _ _ => False
        ctx := CodeAtomLoaded sumLoopAtom pl
        ctxPers := inferInstance
        stackOf := fun _ => 0
        tls := tls }
    FnSpecAt runCfg (pl.atomAddr sumLoopAtom.id) env.ctx
      (env.mkFnSpec .erased 0 sysv2Cc (sumLoopSpec acc n)) := by
  intro env
  let P : MidProg := MidProg.add MidProg.empty 0 sumLoopCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single
      (fun _ _ _ _ hFalse _ => False.elim hFalse)
      lookup_ccSysv2
      (fun envCtx _ _ _ =>
        x86LowerCert_of_check lookup_ccSysv2 (sumLoopCert_ok .erased)
          (X86AtomEnvOk.leaf (calleeStack := env.stackOf) X86.Entails.rfl rfl rfl hNoExt))
  refine fnSpec_of_wpProgCall hLinked lookup_ccSysv2 fun args => ?_
  dsimp only [sumLoopSpec]
  refine X86.pure_elim fun hArgs => ?_
  subst hArgs
  refine wpProgCall_enter_noAllocas (A := x86V4Arch)
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  -- Loop induction on `k = n.toNat` directly over the kernel-verified `sumLoopL2Fn` CFG
  have hLoop : ∀ (k : Nat) (a nBv : BitVec 64), nBv.toNat = k →
      X86.emp ⊢
        wpBlockTerm (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          .erased env.toV4 env.callCfg sumLoopCert.toMidFn.fn ab
          (fun rets => ⌜rets = [.int .w64 (sumDown a k)]⌝)
          (fun rets => ⌜rets = [.int .w64 (sumDown a k)]⌝)
          (fun o _ => runCfg.onExit o) 0 [.int .w64 a, .int .w64 nBv] := by
    intro k
    induction k with
    | zero =>
        intro a nBv hk
        have hn0 : nBv = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hk)
        subst hn0
        prog_steps
        dsimp only [Fact.resolveAlias, Fact.resolveAliasAux, List.length_nil]
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte,
          show ((0#64 &&& 0#64) == 0#64) = true from rfl, ↓reduceIte]
        prog_steps
        exact X86.pure_intro rfl
    | succ k' ih =>
        intro a nBv hk
        have hNe0 : nBv ≠ 0#64 := by
          intro h; subst h; simp at hk
        have hAndNe0 : (nBv &&& nBv) ≠ 0#64 := by simpa using hNe0
        have hPred : (nBv - 1#64).toNat = k' := by
          have hlt := nBv.isLt
          rw [BitVec.toNat_sub]; simp [hk]; omega
        have hNOf : BitVec.ofNat 64 (k' + 1) = nBv := by
          apply BitVec.eq_of_toNat_eq
          have hlt := nBv.isLt
          simp [hk, Nat.mod_eq_of_lt (hk ▸ hlt)]
        prog_steps
        dsimp only [Fact.resolveAlias, Fact.resolveAliasAux, List.length_nil]
        have hCondF : ((nBv &&& nBv) == 0#64) = false := beq_false_of_ne hAndNe0
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, hCondF,
          Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        dsimp only [Fact.resolveAlias, Fact.resolveAliasAux, List.length_nil]
        have hNext := ih (a + nBv) (nBv - 1#64) hPred
        simpa [sumDown, hNOf] using hNext
  exact hLoop n.toNat acc n rfl

/-- Lift `test_sumLoop_fnSpecAt` all the way down to `X86.ExecAt` via `X86.Reaches.iff_execAt`. -/
theorem test_sumLoop_execAt
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    (acc n : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAlign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hDf : rb.rflags.df = false)
    (hRdi : rb.readReg64 .rdi = acc)
    (hRsi : rb.readReg64 .rsi = n) :
    let post : BitVec 64 → X86.SepProp := fun pc' =>
      ⌜pc' = retAddr⌝ ∗
      ∃ₛ rb' : X86Regs,
        ⌜SysvPreserved sysv2Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ⌜readCallConvRets sysv2Cc rb' = [.int .w64 (sumDown acc n.toNat)]⌝
    ((CodeAtomLoaded sumLoopAtom pl ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap) ∗
      (∀ₛ pc', post pc' -∗ X86.ExecAt runCfg pc')) ⊢
      X86.ExecAt runCfg (pl.atomAddr sumLoopAtom.id) := by
  have hFn := test_sumLoop_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) acc n hNoExt
  have hReach := hFn rb retAddr cap hAlign hDf (Nat.zero_le cap)
  have hArgs : readCallConvArgs sysv2Cc rb = [.int .w64 acc, .int .w64 n] := by
    simp [readCallConvArgs, sysv2Cc, mkX86Cc, ProofLib.X86.V4.x86LocEnv, hRdi, hRsi]
  dsimp only [X86EnvCtx.mkFnSpec, sumLoopSpec] at hReach
  rw [hArgs] at hReach
  have hReach' : X86.Reaches runCfg (pl.atomAddr sumLoopAtom.id)
      (CodeAtomLoaded sumLoopAtom pl ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap) _ :=
    X86.Reaches.mono_pre
      (X86.Entails.trans (X86.pure_sepConj_intro_left
        (φ := ([Val.int .w64 acc, Val.int .w64 n] = [Val.int .w64 acc, Val.int .w64 n])) rfl
        X86.Entails.rfl) (by sep_perm))
      hReach
  exact X86.Reaches.iff_execAt.mp hReach'

/-! ## 2. Relocated `R_X86_64_PLT32` Direct `call rel32` `CodeAtom` over Abstract `LinkPlacement` -/

/-- Concrete x86-64 machine code with an `R_X86_64_PLT32` direct `call rel32` relocation:
    - `0x00`: `48 83 EC 08` (`sub rsp, 8`)
    - `0x04`: `E8 00 00 00 00` (`call rel32` with `R_X86_64_PLT32 "callee" -4`)
    - `0x09`: `48 83 C0 01` (`add rax, 1`)
    - `0x0D`: `48 83 C4 08` (`add rsp, 8`)
    - `0x11`: `C3` (`ret`) -/
@[expose] def callPlusOneAtom : CodeAtom where
  id := ⟨"test.o", 20⟩
  debugName := "call_plus_one"
  bytes :=
    [ 0x48#8, 0x83#8, 0xEC#8, 0x08#8,
      0xE8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x83#8, 0xC0#8, 0x01#8,
      0x48#8, 0x83#8, 0xC4#8, 0x08#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 5
        kind := .plt32
        target := .sym "callee" false
        addend := -4 } ]

@[expose] def callPlusOneMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns :=
          [ [0x48#8, 0x83#8, 0xEC#8, 0x08#8]
          , [0xE8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x83#8, 0xC0#8, 0x01#8]
          , [0x48#8, 0x83#8, 0xC4#8, 0x08#8]
          , [0xC3#8] ]
        staticPcs := [0x00#64, 0x04#64, 0x09#64, 0x0D#64, 0x11#64] } ]

@[expose] def callPlusOneL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := .call 1 ccSysv2 [1, 0] :: alu64ImmArithOps .add .addU .addS 0 1#64
        term := .ret [7] } ]

@[expose] def callPlusOneL2Fn : V4Fn :=
  raiseFn .erased callPlusOneL1Fn {}

@[expose] def callPlusOneCert : X86AtomCert where
  atom := callPlusOneAtom
  l1Fn := callPlusOneL1Fn
  l2Fn := callPlusOneL2Fn
  l2Hints := {}
  callees :=
    [ { insnOff := 4
        relocOff := 5
        nextOff := 9
        target := .sym "callee" false
        addend := -4
        symId := 1
        ccId := ccSysv2
        isTail := false } ]
  dataRefs := []
  frameSize := 8
  stackNeed := 16
  ccId := ccSysv2
  machCfg := callPlusOneMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi]]
  blkFrames := [{}]

/-- Kernel-checked `R_X86_64_PLT32` certificate across both `.erased` and `.traced`. -/
theorem callPlusOneCert_ok (lm : LeakModel) : checkX86AtomCert callPlusOneCert lm = true := by
  cases lm <;> decide +kernel

@[expose] def calleeAddSpec (a b : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args => ⌜args = [.int .w64 a, .int .w64 b]⌝
  post := fun _ rets => ⌜rets = [.int .w64 (a + b)]⌝

@[expose] def callPlusOneSpec (a b : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun args => ⌜args = [.int .w64 a, .int .w64 b]⌝
  post := fun _ rets => ⌜rets = [.int .w64 ((a + b) + 1#64)]⌝

/-- End-to-end relocated `R_X86_64_PLT32` call proof over arbitrary abstract `pl : LinkPlacement`:
    `checkX86AtomCert` (`decide +kernel`) → `x86LowerCert_of_check` → `X86ProgLinked` →
    `ABI.FnSpecAt`. -/
theorem test_plt32_call_fnSpecAt
    {runCfg : X86.RunCfg} {lm : LeakModel} [hErased : IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {extCtx : X86.SepProp} [X86.SepPersistent extCtx]
    (a b : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym "callee" false) = false)
    (hCalleeFn : FnSpecAt runCfg (pl.targetBase (.sym "callee" false))
      (CodeAtomLoaded callPlusOneAtom pl ∗ extCtx)
      { cc := sysv2Cc, spec := calleeAddSpec a b, stackNeed := 0, lm := lm, tls := tls }) :
    let ctx := CodeAtomLoaded callPlusOneAtom pl ∗ extCtx
    let env : X86EnvCtx :=
      { symAddr := fun s => if s = 0 then pl.atomAddr callPlusOneAtom.id
                            else pl.targetBase (.sym "callee" false)
        calls := fun s cId sp => s = 1 ∧ cId = ccSysv2 ∧ sp = calleeAddSpec a b
        callsInd := fun _ _ _ => False
        ctx := ctx
        ctxPers := inferInstance
        stackOf := fun s => if s = 0 then 16 else 0
        tls := tls }
    FnSpecAt runCfg (pl.atomAddr callPlusOneAtom.id) ctx
      (env.mkFnSpec lm 0 sysv2Cc (callPlusOneSpec a b)) := by
  intro ctx env
  let P : MidProg := MidProg.add MidProg.empty 0 callPlusOneCert.toMidFn
  have hLinked : X86ProgLinked runCfg lm P env := by
    refine x86ProgLinked_single
      (fun s cId c sp hCall hLk => ?_)
      lookup_ccSysv2
      (fun envCtx hSym _ hCalSound => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_ccSysv2] at hLk
      cases hLk
      exact hCalleeFn
    · refine x86LowerCert_of_check (calleeStack := env.stackOf) lookup_ccSysv2 (callPlusOneCert_ok lm) ?_
      refine
        { codeLoaded := X86.sepConj_elim_left _ _
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [callPlusOneCert, List.mem_singleton] at hc
            subst hc
            refine ⟨hDef, ?_⟩
            rw [hSym]; simp [env]
          calleeSound := fun c hc cc' sp hLk hCall => by
            simp only [callPlusOneCert, List.mem_singleton] at hc
            subst hc
            rw [hSym]
            exact hCalSound 1 ccSysv2 cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [callPlusOneCert, List.mem_singleton] at hc
            subst hc
            simp [env, callPlusOneCert]
          dataRefAddrs := fun _ hd => by simp [callPlusOneCert] at hd }
  refine fnSpec_of_wpProgCall hLinked lookup_ccSysv2 fun args => ?_
  dsimp only [callPlusOneSpec]
  refine X86.pure_elim fun hArgs => ?_
  subst hArgs
  refine wpProgCall_enter_noAllocas (A := x86V4Arch)
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  rw [hErased.eq_erased]
  prog_steps
  refine wpProgOps_call_ext (A := x86V4Arch) (ext := env.toV4) (P := P) (sym := 1)
    (cc := ccSysv2) (spec := calleeAddSpec a b) (F := X86.emp)
    (by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty])
    ⟨rfl, rfl, rfl⟩
    (X86.pure_sepConj_intro_left rfl X86.Entails.rfl)
    (fun rets => X86.Entails.trans (X86.sepConj_elim_left _ X86.emp)
      (X86.pure_elim fun hRets => by
        subst hRets
        prog_steps
        exact X86.pure_intro rfl))

/-! ## 3. Relocated `R_X86_64_PC32` RIP-Relative `lea` `CodeAtom` over Abstract `LinkPlacement` -/

/-- Concrete x86-64 machine code with an `R_X86_64_PC32` RIP-relative `lea` relocation:
    - `0x00`: `48 8D 05 00 00 00 00` (`lea rax, [rip + disp32]` with `R_X86_64_PC32 "global_data" -4`)
    - `0x07`: `C3` (`ret`) -/
@[expose] def leaGlobalAtom : CodeAtom where
  id := ⟨"test.o", 30⟩
  debugName := "lea_global"
  bytes :=
    [ 0x48#8, 0x8D#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 3
        kind := .pc32
        target := .sym "global_data" false
        addend := -4 } ]

@[expose] def leaGlobalMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns := [[0x48#8, 0x8D#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8], [0xC3#8]]
        staticPcs := [0x00#64, 0x07#64] } ]

@[expose] def leaGlobalL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.symAddr 2 0) []]
        term := .ret [0] } ]

@[expose] def leaGlobalL2Fn : V4Fn :=
  raiseFn .erased leaGlobalL1Fn {}

@[expose] def leaGlobalCert : X86AtomCert where
  atom := leaGlobalAtom
  l1Fn := leaGlobalL1Fn
  l2Fn := leaGlobalL2Fn
  l2Hints := {}
  callees := []
  dataRefs :=
    [ { insnOff := 0
        relocOff := 3
        nextOff := 7
        target := .sym "global_data" false
        addend := -4
        symId := 2
        isGot := false } ]
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv2
  machCfg := leaGlobalMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi]]
  blkFrames := [{}]

/-- Kernel-checked `R_X86_64_PC32` certificate across both `.erased` and `.traced`. -/
theorem leaGlobalCert_ok (lm : LeakModel) : checkX86AtomCert leaGlobalCert lm = true := by
  cases lm <;> decide +kernel

@[expose] def leaGlobalSpec (addr : BitVec 64) : V4CallSpec X86.SepProp where
  cc := ccSysv2
  pre := fun _ => X86.emp
  post := fun _ rets => ⌜rets = [.int .w64 addr]⌝

/-- End-to-end relocated `R_X86_64_PC32` RIP-relative `lea` proof over abstract `pl : LinkPlacement`:
    `checkX86AtomCert` (`decide +kernel`) → `x86LowerCert_of_check` → `X86ProgLinked` →
    `ABI.FnSpecAt` proving `rax = pl.targetBase (.sym "global_data")`. -/
theorem test_pc32_lea_fnSpecAt
    {runCfg : X86.RunCfg} {lm : LeakModel} [hErased : IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {pl : LinkPlacement}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDef : pl.isUndefWeakTarget (.sym "global_data" false) = false) :
    let env : X86EnvCtx :=
      { symAddr := fun s => if s = 0 then pl.atomAddr leaGlobalAtom.id
                            else pl.targetBase (.sym "global_data" false)
        calls := fun _ _ _ => False
        callsInd := fun _ _ _ => False
        ctx := CodeAtomLoaded leaGlobalAtom pl
        ctxPers := inferInstance
        stackOf := fun _ => 0
        tls := tls }
    FnSpecAt runCfg (pl.atomAddr leaGlobalAtom.id) env.ctx
      (env.mkFnSpec lm 0 sysv2Cc (leaGlobalSpec (pl.targetBase (.sym "global_data" false)))) := by
  intro env
  let P : MidProg := MidProg.add MidProg.empty 0 leaGlobalCert.toMidFn
  have hLinked : X86ProgLinked runCfg lm P env :=
    x86ProgLinked_single
      (fun _ _ _ _ hFalse _ => False.elim hFalse)
      lookup_ccSysv2
      (fun envCtx hSym _ _ =>
        x86LowerCert_of_check (calleeStack := env.stackOf) lookup_ccSysv2 (leaGlobalCert_ok lm)
          { codeLoaded := X86.Entails.rfl
            noExtern := hNoExt
            calleeAddrs := fun _ hc => by simp [leaGlobalCert] at hc
            calleeSound := fun _ hc => by simp [leaGlobalCert] at hc
            calleeStacks := fun _ hc => by simp [leaGlobalCert] at hc
            dataRefAddrs := fun d hd => by
              simp only [leaGlobalCert, List.mem_singleton] at hd
              subst hd
              refine ⟨hDef, ?_⟩
              rw [hSym]; simp [env, X86DataRefSite.effAddend] })
  refine fnSpec_of_wpProgCall hLinked lookup_ccSysv2 fun args => ?_
  dsimp only [leaGlobalSpec]
  refine wpProgCall_enter_noAllocas (A := x86V4Arch)
    (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  rw [hErased.eq_erased]
  prog_steps
  exact X86.pure_intro (by
    simp [env, progArch, midArch, x86V4Arch, ProofLib.X86.V4.x86V4ArchWith, X86EnvCtx.toV4])

/-! ## 4. Frame-Pointer + Local Stack `Alloca` + Callee-Saved Preservation Across Calls -/

/-- Concrete x86-64 machine code using `rbp` frame pointer, a 24-byte local stack `alloca`,
    callee-saved `rbx` preserved across a relocated `R_X86_64_PLT32` call, and `lea rdi, [rbp - 32]`:
    - `0x00`: `55`                     (`push rbp`)
    - `0x01`: `48 89 E5`               (`mov rbp, rsp` → `.allocaAddr 0 32`)
    - `0x04`: `53`                     (`push rbx`)
    - `0x05`: `48 83 EC 18`            (`sub rsp, 24`)
    - `0x09`: `48 89 FB`               (`mov rbx, rdi`)
    - `0x0C`: `48 8D 7D E0`            (`lea rdi, [rbp - 32]`)
    - `0x10`: `E8 00 00 00 00`         (`call callee`, `R_X86_64_PLT32` at +17)
    - `0x15`: `48 01 D8`               (`add rax, rbx`)
    - `0x18`: `48 83 C4 18`            (`add rsp, 24`)
    - `0x1C`: `5B`                     (`pop rbx`)
    - `0x1D`: `5D`                     (`pop rbp`)
    - `0x1E`: `C3`                     (`ret`) -/
@[expose] def frameAllocaAtom : CodeAtom where
  id := ⟨"test.o", 40⟩
  debugName := "frame_alloca_call"
  bytes :=
    [ 0x55#8,
      0x48#8, 0x89#8, 0xE5#8,
      0x53#8,
      0x48#8, 0x83#8, 0xEC#8, 0x18#8,
      0x48#8, 0x89#8, 0xFB#8,
      0x48#8, 0x8D#8, 0x7D#8, 0xE0#8,
      0xE8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x01#8, 0xD8#8,
      0x48#8, 0x83#8, 0xC4#8, 0x18#8,
      0x5B#8,
      0x5D#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 17
        kind := .plt32
        target := .sym "callee" false
        addend := -4 } ]

@[expose] def frameAllocaMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns :=
          [ [0x55#8]
          , [0x48#8, 0x89#8, 0xE5#8]
          , [0x53#8]
          , [0x48#8, 0x83#8, 0xEC#8, 0x18#8]
          , [0x48#8, 0x89#8, 0xFB#8]
          , [0x48#8, 0x8D#8, 0x7D#8, 0xE0#8]
          , [0xE8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x01#8, 0xD8#8]
          , [0x48#8, 0x83#8, 0xC4#8, 0x18#8]
          , [0x5B#8]
          , [0x5D#8]
          , [0xC3#8] ]
        staticPcs := [0x00#64, 0x01#64, 0x04#64, 0x05#64, 0x09#64, 0x0C#64,
                      0x10#64, 0x15#64, 0x18#64, 0x1C#64, 0x1D#64, 0x1E#64] } ]

@[expose] def frameAllocaL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  allocas := [{ size := 24, align := 8 }]
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [.pure (.allocaAddr 0 32) []] ++
          baseDispOps (BitVec.ofInt 64 (-32)) 0 ++
          [.call 1 ccSysv2 [0, 3]] ++
          alu64ArithOps .add .addU .addS 0 5
        term := .ret [7] } ]

@[expose] def frameAllocaL2Fn : V4Fn :=
  raiseFn .erased frameAllocaL1Fn {}

@[expose] def frameAllocaCert : X86AtomCert where
  atom := frameAllocaAtom
  l1Fn := frameAllocaL1Fn
  l2Fn := frameAllocaL2Fn
  l2Hints := {}
  callees :=
    [ { insnOff := 16
        relocOff := 17
        nextOff := 21
        target := .sym "callee" false
        addend := -4
        symId := 1
        ccId := ccSysv2
        isTail := false } ]
  dataRefs := []
  frameSize := 40
  stackNeed := 48
  ccId := ccSysv2
  machCfg := frameAllocaMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi]]
  blkFrames := [{}]

/-- Kernel-checked frame-pointer + 24-byte stack `alloca` + callee-saved preservation certificate
    across both `.erased` and `.traced`. -/
theorem frameAllocaCert_ok (lm : LeakModel) : checkX86AtomCert frameAllocaCert lm = true := by
  cases lm <;> decide +kernel

/-- Soundness lowering for `frameAllocaCert` into `X86LowerCert`. -/
theorem frameAllocaCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvOk runCfg lm tls ctx pl envCtx calleeStack frameAllocaCert) :
    X86LowerCert runCfg (pl.atomAddr frameAllocaAtom.id) ctx envCtx sysv2Cc 48 lm tls
      frameAllocaCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv2 (frameAllocaCert_ok lm) hEnv

/-! ## 5. 8-Bit/32-Bit ALU, SIB `movzbl`/`movb`/`leal`, `ja` Branch, and Void `ret` -/

/-- Concrete x86-64 machine code exercising SIB `movzbl`/`movb`, 8-bit `addb`/`cmpb`, `ja`,
    32-bit `leal`, and void `ret` (`.undef (.int .w64)`):
    - `0x00`: `0F B6 04 37` (`movzbl (%rdi,%rsi,1), %eax`)
    - `0x04`: `04 9F`       (`addb $-97, %al`)
    - `0x06`: `3C 1A`       (`cmpb $26, %al`)
    - `0x08`: `77 07`       (`ja +7` → `0x11`)
    - `0x0A`: `8D 48 E0`    (`leal -32(%rax), %ecx`)
    - `0x0D`: `88 0C 37`    (`movb %cl, (%rdi,%rsi,1)`)
    - `0x10`: `C3`          (`ret` — void, `rax` untouched/clobbered)
    - `0x11`: `C3`          (`ret` — void, `rax` materialized via `.undef`) -/
@[expose] def sibByteAluVoidAtom : CodeAtom where
  id := ⟨"test.o", 50⟩
  debugName := "sib_byte_alu_void"
  bytes :=
    [ 0x0F#8, 0xB6#8, 0x04#8, 0x37#8,
      0x04#8, 0x9F#8,
      0x3C#8, 0x1A#8,
      0x77#8, 0x07#8,
      0x8D#8, 0x48#8, 0xE0#8,
      0x88#8, 0x0C#8, 0x37#8,
      0xC3#8,
      0xC3#8 ]
  align := 16
  relocs := []

@[expose] def sibByteAluVoidMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x00#64
        insns :=
          [ [0x0F#8, 0xB6#8, 0x04#8, 0x37#8]
          , [0x04#8, 0x9F#8]
          , [0x3C#8, 0x1A#8]
          , [0x77#8, 0x07#8] ]
        staticPcs := [0x00#64, 0x04#64, 0x06#64, 0x08#64] }
    , { addr := 0x0A#64
        insns :=
          [ [0x8D#8, 0x48#8, 0xE0#8]
          , [0x88#8, 0x0C#8, 0x37#8]
          , [0xC3#8] ]
        staticPcs := [0x0A#64, 0x0D#64, 0x10#64] }
    , { addr := 0x11#64
        insns := [[0xC3#8]]
        staticPcs := [0x11#64] } ]

@[expose] def sibByteAluVoidL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          -- movzbl (%rdi,%rsi,1), %eax (SIB base=1, idx=0, disp=0; 3 addr ops + 2 load/zext ops = 5 ops)
          [.pure (.bin .add .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.bin .add .w64) [1, 0],
           .load .w8 0, .pure (.zext .w8 .w64) [0]] ++
          -- addb $-97, %al (11 ops; rax at 0 before -> result at 6 after)
          alu8ImmArithOps .add .addU .addS 0 0x9F#8 ++
          -- cmpb $26, %al (9 ops; rax at 6 before -> cf at 4, zf at 3 after)
          cmpReg8ImmOps 0x1A#8 6 ++
          -- ja condition: !(cf || zf) (2 ops -> cond at 0)
          [.pure .boolOr [4, 3], .pure .boolNot [0]]
        term := .condBr 0 2 [] 1 [28, 27, 17] }
    , { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          -- leal -32(%rax), %ecx (baseDispOps (-32) 0 + trunc/zext = 4 ops -> rcx at 0)
          baseDispOps (BitVec.ofInt 64 (-32)) 0 ++
          [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]] ++
          -- movb %cl, (%rdi,%rsi,1) (SIB base=6, idx=5, disp=0; 3 addr ops + trunc + store = 4 pushed)
          [.pure (.bin .add .w64) [6, 5], .pure (.const .w64 0#64) [], .pure (.bin .add .w64) [1, 0],
           .pure (.trunc .w64 .w8) [3], .store .w8 1 0]
        term := .ret [8] }
    , { params := []
        ops := [.undef (.int .w64)]
        term := .ret [0] } ]

@[expose] def sibByteAluVoidL2Fn : V4Fn :=
  raiseFn .erased sibByteAluVoidL1Fn {}

@[expose] def sibByteAluVoidCert : X86AtomCert where
  atom := sibByteAluVoidAtom
  l1Fn := sibByteAluVoidL1Fn
  l2Fn := sibByteAluVoidL2Fn
  l2Hints := {}
  callees := []
  dataRefs := []
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv2
  machCfg := sibByteAluVoidMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi], [.gpr .rdi, .gpr .rsi, .gpr .rax], []]
  blkFrames := [{}, {}, {}]

/-- Kernel-checked SIB `movzbl`/`movb`/`leal`, 8-bit `addb`/`cmpb`, `ja`, and void `ret`
    (`.undef`) certificate across both `.erased` and `.traced`. -/
theorem sibByteAluVoidCert_ok (lm : LeakModel) : checkX86AtomCert sibByteAluVoidCert lm = true := by
  cases lm <;> decide +kernel

/-- Soundness lowering for `sibByteAluVoidCert` into `X86LowerCert`. -/
theorem sibByteAluVoidCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded sibByteAluVoidAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr sibByteAluVoidAtom.id) ctx envCtx sysv2Cc 0 lm tls
      sibByteAluVoidCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv2 (sibByteAluVoidCert_ok lm)
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-! ## 6. Extended ALU/Shifts/Mul/BitOps, Relocated Data Refs, GOT Calls + Scratch `push`, & Cold `ud2` -/

private theorem lookup_ccSysv6 :
    x86CallConvTable.lookup ccSysv6 =
      some (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) := rfl

private theorem lookup_ccSysvFloat1Ret2 :
    x86CertCallConvTable.lookup ccSysvFloat1Ret2 =
      some (mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax, .gpr .rdx]
        [.int .w64, .v128] [.int .w64, .int .w64]) := rfl

/-- Exercises mem-dst `cmpb`, unbound `sete`, `inc`, `neg`, `shl`, 128-bit `mul`, and `bsr`. -/
@[expose] def wave2AluMixAtom : CodeAtom where
  id := ⟨"test.o", 60⟩
  debugName := "wave2_alu_mix"
  bytes :=
    [ 0x80#8, 0x3C#8, 0x37#8, 0x0A#8,
      0x41#8, 0x0F#8, 0x94#8, 0xC2#8,
      0x48#8, 0xFF#8, 0xC6#8,
      0x48#8, 0xF7#8, 0xDE#8,
      0x48#8, 0xC1#8, 0xE6#8, 0x03#8,
      0x48#8, 0x89#8, 0xF0#8,
      0x48#8, 0xF7#8, 0xE2#8,
      0x48#8, 0x0F#8, 0xBD#8, 0xC0#8,
      0x49#8, 0x0F#8, 0xB6#8, 0xCA#8,
      0x48#8, 0x01#8, 0xC8#8,
      0xC3#8 ]
  align := 16
  relocs := []

@[expose] def wave2AluMixMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x80#8, 0x3c#8, 0x37#8, 0x0a#8], [0x41#8, 0x0f#8, 0x94#8, 0xc2#8]
          , [0x48#8, 0xff#8, 0xc6#8], [0x48#8, 0xf7#8, 0xde#8]
          , [0x48#8, 0xc1#8, 0xe6#8, 0x03#8], [0x48#8, 0x89#8, 0xf0#8]
          , [0x48#8, 0xf7#8, 0xe2#8], [0x48#8, 0x0f#8, 0xbd#8, 0xc0#8]
          , [0x49#8, 0x0f#8, 0xb6#8, 0xca#8], [0x48#8, 0x01#8, 0xc8#8], [0xc3#8] ]
        staticPcs :=
          [0x0#64, 0x4#64, 0x8#64, 0xb#64, 0xe#64, 0x12#64, 0x15#64, 0x18#64, 0x1c#64, 0x20#64, 0x23#64] } ]

@[expose] def wave2AluMixL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [.pure (.bin .add .w64) [5, 4], .pure (.const .w64 0x0#64) [], .pure (.bin .add .w64) [1, 0]] ++
          [.load .w8 0] ++ [.pure (.const .w8 0x0a#8) []] ++
          [.pure (.bin .sub .w8) [1, 0], .pure (.const .w8 0x00#8) [], .pure (.cmp .eq .w8) [1, 0],
           .pure (.cmp .slt .w8) [2, 1], .pure (.ovf .subU .w8) [5, 4], .pure (.ovf .subS .w8) [6, 5],
           .pure .parity8 [5]] ++
          [.undef (.int .w64), .pure (.const .w64 1#64) [], .pure (.const .w64 0#64) [],
           .pure (.select (.int .w64)) [7, 1, 0], .pure (.insertBits .w64 0 8) [3, 0]] ++
          incReg64Ops 21 ++ neg64Ops 6 ++
          [.pure (.const .w64 0x3#64) [], .pure (.bin .shl .w64) [8, 0], .pure (.const .w64 0x0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1], .pure (.const .w64 0x3d#64) [],
           .pure (.bin .lshr .w64) [13, 0], .pure (.const .w64 0x1#64) [], .pure (.bin .and .w64) [1, 0],
           .pure (.cmp .ne .w64) [0, 6], .pure (.trunc .w64 .w8) [8], .pure .parity8 [0]] ++
          [.pure (.bin .mul .w64) [10, 48], .pure (.bin .mulhU .w64) [11, 49],
           .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]] ++
          bsrReg64Ops 3 3 ++
          [.pure (.trunc .w64 .w8) [43], .pure (.zext .w8 .w64) [0]] ++
          alu64ArithOps .add .addU .addS 7 0
        term := .ret [7] } ]

@[expose] def wave2AluMixL2Fn : V4Fn :=
  raiseFn .erased wave2AluMixL1Fn {}

@[expose] def wave2AluMixCert : X86AtomCert where
  atom := wave2AluMixAtom
  l1Fn := wave2AluMixL1Fn
  l2Fn := wave2AluMixL2Fn
  l2Hints := {}
  callees := []
  dataRefs := []
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv6
  machCfg := wave2AluMixMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave2AluMixCert_ok : checkX86AtomCert wave2AluMixCert .erased = true := by
  decide +kernel

theorem wave2AluMixCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave2AluMixAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave2AluMixAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 .erased tls
      wave2AluMixCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 wave2AluMixCert_ok
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-- Exercises `ccSysvFloat1Ret2`, caller-saved scratch `push %rax`, `movq %xmm0, %rdi` immediately
    preceding a 6-byte `call *helper_fn@GOTPCREL(%rip)` (tight GOT6 span), and 2-register return. -/
@[expose] def wave2FloatGotAtom : CodeAtom where
  id := ⟨"test.o", 61⟩
  debugName := "wave2_float_got"
  bytes :=
    [ 0x50#8,
      0x66#8, 0x48#8, 0x0F#8, 0x7E#8, 0xC7#8,
      0xFF#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x89#8, 0xC2#8,
      0x48#8, 0x83#8, 0xC4#8, 0x08#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 8, kind := .rexGotpcrelx, target := .sym "helper_fn" false, addend := (-4) } ]

@[expose] def wave2FloatGotMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x50#8]
          , [0x66#8, 0x48#8, 0x0f#8, 0x7e#8, 0xc7#8]
          , [0xff#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x89#8, 0xc2#8]
          , [0x48#8, 0x83#8, 0xc4#8, 0x08#8]
          , [0xc3#8] ]
        staticPcs := [0x0#64, 0x1#64, 0x6#64, 0xc#64, 0xf#64, 0x13#64] } ]

@[expose] def wave2FloatGotL1Fn : V4Fn where
  cc := ccSysvFloat1Ret2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .v128]
        ops :=
          [.pure (.trunc .w64 .w64) [0],
           .undef (.int .w64), .undef (.int .w64), .undef (.int .w64),
           .undef (.int .w64), .undef (.int .w64),
           .call 1 ccSysv6 [5, 4, 3, 2, 1, 0]]
        term := .ret [0, 0] } ]

@[expose] def wave2FloatGotL2Fn : V4Fn :=
  raiseFn .erased wave2FloatGotL1Fn {}

@[expose] def wave2FloatGotCert : X86AtomCert where
  atom := wave2FloatGotAtom
  l1Fn := wave2FloatGotL1Fn
  l2Fn := wave2FloatGotL2Fn
  l2Hints := {}
  callees :=
    [ { insnOff := 6
        relocOff := 8
        nextOff := 12
        target := .sym "helper_fn" false
        addend := (-4)
        symId := 1
        ccId := ccSysv6
        isTail := false
        isGot := true } ]
  dataRefs := []
  frameSize := 8
  stackNeed := 16
  ccId := ccSysvFloat1Ret2
  machCfg := wave2FloatGotMachCfg
  blkParamLocs := [[.gpr .rdi, .xmm .xmm0]]
  blkFrames := [{}]

theorem wave2FloatGotCert_ok : checkX86AtomCert wave2FloatGotCert .erased = true := by
  decide +kernel

theorem wave2FloatGotCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack wave2FloatGotCert) :
    X86LowerCert runCfg (pl.atomAddr wave2FloatGotAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax, .gpr .rdx]
        [.int .w64, .v128] [.int .w64, .int .w64]) 16 .erased tls
      wave2FloatGotCert.toMidFn :=
  x86LowerCert_of_check_ext lookup_ccSysvFloat1Ret2 wave2FloatGotCert_ok hEnv

/-- Exercises `.abs32MovImm`, `.abs32sDisp` indexed table load, and `.pc32Load` RIP-relative load. -/
@[expose] def wave2DataRefsAtom : CodeAtom where
  id := ⟨"test.o", 62⟩
  debugName := "wave2_data_refs"
  bytes :=
    [ 0xB8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x8B#8, 0x0C#8, 0xFD#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x8B#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x01#8, 0xC8#8,
      0x48#8, 0x01#8, 0xD0#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 1, kind := .abs32, target := .sym "tbl_a" false, addend := 0 }
    , { offset := 9, kind := .abs32s, target := .sym "tbl_b" false, addend := 16 }
    , { offset := 16, kind := .pc32, target := .sym "const_c" false, addend := (-4) } ]

@[expose] def wave2DataRefsMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0xb8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x8b#8, 0x0c#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x8b#8, 0x15#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x01#8, 0xc8#8]
          , [0x48#8, 0x01#8, 0xd0#8]
          , [0xc3#8] ]
        staticPcs := [0x0#64, 0x5#64, 0xd#64, 0x14#64, 0x17#64, 0x1a#64] } ]

@[expose] def wave2DataRefsL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [.pure (.symAddr 1 0) []] ++
          [.pure (.const .w64 0x3#64) [], .pure (.bin .shl .w64) [7, 0],
           .pure (.symAddr 2 0) [], .pure (.bin .add .w64) [1, 0]] ++
          [.load .w64 0] ++ [.pure (.symAddr 3 0) []] ++ [.load .w64 0] ++
          alu64ArithOps .add .addU .addS 7 2 ++ alu64ArithOps .add .addU .addS 7 8
        term := .ret [7] } ]

@[expose] def wave2DataRefsL2Fn : V4Fn :=
  raiseFn .erased wave2DataRefsL1Fn {}

@[expose] def wave2DataRefsCert : X86AtomCert where
  atom := wave2DataRefsAtom
  l1Fn := wave2DataRefsL1Fn
  l2Fn := wave2DataRefsL2Fn
  l2Hints := {}
  callees := []
  dataRefs :=
    [ { insnOff := 0, relocOff := 1, nextOff := 5, target := .sym "tbl_a" false, addend := 0,
        symId := 1, isGot := false, kind := .abs32MovImm }
    , { insnOff := 5, relocOff := 9, nextOff := 13, target := .sym "tbl_b" false, addend := 16,
        symId := 2, isGot := false, kind := .abs32sDisp }
    , { insnOff := 13, relocOff := 16, nextOff := 20, target := .sym "const_c" false, addend := (-4),
        symId := 3, isGot := false, kind := .pc32Load } ]
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv6
  machCfg := wave2DataRefsMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave2DataRefsCert_ok : checkX86AtomCert wave2DataRefsCert .erased = true := by
  decide +kernel

theorem wave2DataRefsCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvOk runCfg .erased tls ctx pl envCtx calleeStack wave2DataRefsCert) :
    X86LowerCert runCfg (pl.atomAddr wave2DataRefsAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 .erased tls
      wave2DataRefsCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 wave2DataRefsCert_ok hEnv

/-- Exercises cold trap (`ud2` `0x0F 0x0B`) lowering to `Term.unreachable`. -/
@[expose] def wave2ColdTrapAtom : CodeAtom where
  id := ⟨"test.o", 63⟩
  debugName := "wave2_cold_trap"
  bytes :=
    [ 0x48#8, 0x85#8, 0xFF#8,
      0x74#8, 0x04#8,
      0x48#8, 0x89#8, 0xF8#8,
      0xC3#8,
      0x0F#8, 0x0B#8 ]
  align := 16
  relocs := []

@[expose] def wave2ColdTrapMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x85#8, 0xff#8], [0x74#8, 0x04#8]]
        staticPcs := [0x0#64, 0x3#64] }
    , { addr := 0x5#64
        insns := [[0x48#8, 0x89#8, 0xf8#8], [0xc3#8]]
        staticPcs := [0x5#64, 0x8#64] }
    , { addr := 0x9#64
        insns := [[0x0f#8, 0x0b#8]]
        staticPcs := [0x9#64] } ]

@[expose] def wave2ColdTrapL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := testReg64Reg64Ops 5 5
        term := .condBr 5 2 [] 1 [14] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] }
    , { params := []
        ops := []
        term := .unreachable } ]

@[expose] def wave2ColdTrapL2Fn : V4Fn :=
  raiseFn .erased wave2ColdTrapL1Fn {}

@[expose] def wave2ColdTrapCert : X86AtomCert where
  atom := wave2ColdTrapAtom
  l1Fn := wave2ColdTrapL1Fn
  l2Fn := wave2ColdTrapL2Fn
  l2Hints := {}
  callees := []
  dataRefs := []
  frameSize := 0
  stackNeed := 0
  ccId := ccSysv6
  machCfg := wave2ColdTrapMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9], [.gpr .rdi], []]
  blkFrames := [{}, {}, {}]

theorem wave2ColdTrapCert_ok (lm : LeakModel) : checkX86AtomCert wave2ColdTrapCert lm = true := by
  cases lm <;> decide +kernel

theorem wave2ColdTrapCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave2ColdTrapAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave2ColdTrapAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 lm tls
      wave2ColdTrapCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 (wave2ColdTrapCert_ok lm)
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-! ## Wave 3 Coverage: Stack Alignment, Indirect Calls, Jump-Table Switch, Reloc Ext, SIMD, & Atomics -/

private theorem lookup_ccSysv6_ext :
    x86CertCallConvTable.lookup ccSysv6 =
      some (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) := rfl

/-- Exercises scratch alignment `push %rax` / `pop %rcx` (`allocSz = 0`, `frameSize = 8`). -/
@[expose] def wave3ScratchPopAtom : CodeAtom where
  id := ⟨"test.o", 70⟩
  debugName := "wave3_scratch_pop"
  bytes := [0x50#8, 0x48#8, 0x89#8, 0xf8#8, 0x59#8, 0xc3#8]
  align := 16
  relocs := []

@[expose] def wave3ScratchPopMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x50#8], [0x48#8, 0x89#8, 0xf8#8], [0x59#8], [0xc3#8]]
        staticPcs := [0x0#64, 0x1#64, 0x4#64, 0x5#64] } ]

@[expose] def wave3ScratchPopL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := []
        term := .ret [5] } ]

@[expose] def wave3ScratchPopCert : X86AtomCert where
  atom := wave3ScratchPopAtom
  l1Fn := wave3ScratchPopL1Fn
  l2Fn := raiseFn .erased wave3ScratchPopL1Fn {}
  l2Hints := {}
  stackNeed := 8
  frameSize := 8
  ccId := ccSysv6
  machCfg := wave3ScratchPopMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave3ScratchPopCert_ok (lm : LeakModel) : checkX86AtomCert wave3ScratchPopCert lm = true := by
  cases lm <;> decide +kernel

theorem wave3ScratchPopCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave3ScratchPopAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave3ScratchPopAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 8 lm tls
      wave3ScratchPopCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 (wave3ScratchPopCert_ok lm)
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-- Exercises stack-argument `push %rdi` inside an active alloca frame (`allocSz = 16`, `frameSize = 24`)
    and verifies the 16-byte stack alignment invariant carried by `toMidFn.abPred`. -/
@[expose] def wave3AllocaPushAtom : CodeAtom where
  id := ⟨"test.o", 71⟩
  debugName := "wave3_alloca_push"
  bytes :=
    [ 0x55#8, 0x48#8, 0x83#8, 0xec#8, 0x08#8, 0x57#8, 0x48#8, 0x89#8, 0xf8#8,
      0x48#8, 0x83#8, 0xc4#8, 0x10#8, 0x5d#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave3AllocaPushMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x55#8], [0x48#8, 0x83#8, 0xec#8, 0x08#8], [0x57#8], [0x48#8, 0x89#8, 0xf8#8]
          , [0x48#8, 0x83#8, 0xc4#8, 0x10#8], [0x5d#8], [0xc3#8] ]
        staticPcs := [0x0#64, 0x1#64, 0x5#64, 0x6#64, 0x9#64, 0xd#64, 0xe#64] } ]

@[expose] def wave3AllocaPushL1Fn : V4Fn where
  cc := ccSysv6
  allocas := [{ size := 16, align := 8 }]
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := [.pure (.allocaAddr 0 0) [], .store .w64 0 6]
        term := .ret [6] } ]

@[expose] def wave3AllocaPushCert : X86AtomCert where
  atom := wave3AllocaPushAtom
  l1Fn := wave3AllocaPushL1Fn
  l2Fn := raiseFn .erased wave3AllocaPushL1Fn {}
  l2Hints := {}
  stackNeed := 24
  frameSize := 24
  ccId := ccSysv6
  machCfg := wave3AllocaPushMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave3AllocaPushCert_ok : checkX86AtomCert wave3AllocaPushCert .erased = true := by
  decide +kernel

/-- Explicit check that `X86AtomCert.toMidFn.abPred` guarantees 16-byte stack alignment of `ab 0`
    for a non-empty alloca frame with `frameSize = 24` (`frameSize + 8 = 32 ≡ 0 (mod 16)`). -/
theorem wave3AllocaPush_abPred_aligned16 (ab : AllocaId → BitVec 64)
    (hAb : wave3AllocaPushCert.toMidFn.abPred ab) :
    (ab 0).toNat % 16 = 0 := by
  dsimp only [X86AtomCert.toMidFn, X86AtomCert.abPred, wave3AllocaPushCert,
    certAllocaSize, wave3AllocaPushL1Fn] at hAb
  rcases hAb with h0 | ⟨hAlign, _⟩
  · cases h0
  · have h32 : BitVec.ofNat 64 (24 + 8) = 32#64 := rfl
    rw [h32] at hAlign
    bv_omega

theorem wave3AllocaPushCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave3AllocaPushAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave3AllocaPushAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 24 .erased tls
      wave3AllocaPushCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 wave3AllocaPushCert_ok
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-- Exercises indirect register call (`call *%rdi`) with `hasCallInd := true`. -/
@[expose] def wave3CallIndRegAtom : CodeAtom where
  id := ⟨"test.o", 72⟩
  debugName := "wave3_call_ind_reg"
  bytes := [0x48#8, 0x83#8, 0xec#8, 0x08#8, 0xff#8, 0xd7#8, 0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0xc3#8]
  align := 16
  relocs := []

@[expose] def wave3CallIndRegMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x83#8, 0xec#8, 0x08#8], [0xff#8, 0xd7#8], [0x48#8, 0x83#8, 0xc4#8, 0x08#8], [0xc3#8]]
        staticPcs := [0x0#64, 0x4#64, 0x6#64, 0xa#64] } ]

@[expose] def wave3CallIndRegL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := [.callInd 5 ccSysv6 [5, 4, 3, 2, 1, 0]]
        term := .ret [0] } ]

@[expose] def wave3CallIndRegCert : X86AtomCert where
  atom := wave3CallIndRegAtom
  l1Fn := wave3CallIndRegL1Fn
  l2Fn := raiseFn .erased wave3CallIndRegL1Fn {}
  l2Hints := {}
  stackNeed := 16
  frameSize := 8
  ccId := ccSysv6
  machCfg := wave3CallIndRegMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]
  hasCallInd := true

theorem wave3CallIndRegCert_ok (lm : LeakModel) : checkX86AtomCert wave3CallIndRegCert lm = true := by
  cases lm <;> decide +kernel

theorem wave3CallIndRegCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack wave3CallIndRegCert) :
    X86LowerCert runCfg (pl.atomAddr wave3CallIndRegAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 16 lm tls
      wave3CallIndRegCert.toMidFn :=
  x86LowerCert_of_check_ext lookup_ccSysv6_ext (wave3CallIndRegCert_ok lm) hEnv

/-- Exercises indirect memory call (`call *8(%rdi)`) with `hasCallInd := true`. -/
@[expose] def wave3CallIndMemAtom : CodeAtom where
  id := ⟨"test.o", 73⟩
  debugName := "wave3_call_ind_mem"
  bytes :=
    [ 0x48#8, 0x83#8, 0xec#8, 0x08#8, 0xff#8, 0x57#8, 0x08#8,
      0x48#8, 0x83#8, 0xc4#8, 0x08#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave3CallIndMemMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x83#8, 0xec#8, 0x08#8], [0xff#8, 0x57#8, 0x08#8], [0x48#8, 0x83#8, 0xc4#8, 0x08#8], [0xc3#8]]
        staticPcs := [0x0#64, 0x4#64, 0x7#64, 0xb#64] } ]

@[expose] def wave3CallIndMemL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := baseDispOps 0x8#64 5 ++ [.load .w64 0] ++ [.callInd 0 ccSysv6 [8, 7, 6, 5, 4, 3]]
        term := .ret [0] } ]

@[expose] def wave3CallIndMemCert : X86AtomCert where
  atom := wave3CallIndMemAtom
  l1Fn := wave3CallIndMemL1Fn
  l2Fn := raiseFn .erased wave3CallIndMemL1Fn {}
  l2Hints := {}
  stackNeed := 16
  frameSize := 8
  ccId := ccSysv6
  machCfg := wave3CallIndMemMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]
  hasCallInd := true

theorem wave3CallIndMemCert_ok : checkX86AtomCert wave3CallIndMemCert .erased = true := by
  decide +kernel

theorem wave3CallIndMemCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack wave3CallIndMemCert) :
    X86LowerCert runCfg (pl.atomAddr wave3CallIndMemAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 16 .erased tls
      wave3CallIndMemCert.toMidFn :=
  x86LowerCert_of_check_ext lookup_ccSysv6_ext wave3CallIndMemCert_ok hEnv

/-- Exercises dense jump-table switch (`jmp *w3_jt(,%rax,8)`) via `switchSites` and `Term.switch`. -/
@[expose] def wave3SwitchAtom : CodeAtom where
  id := ⟨"test.o", 74⟩
  debugName := "wave3_switch"
  bytes :=
    [ 0x48#8, 0x89#8, 0xf8#8,
      0xff#8, 0x24#8, 0xc5#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0xc3#8,
      0xb8#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8, 0xc3#8 ]
  align := 16
  relocs := [{ offset := 6, kind := .abs32s, target := .sym "w3_jt" false, addend := 0 }]

@[expose] def wave3SwitchMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x89#8, 0xf8#8], [0xff#8, 0x24#8, 0xc5#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]]
        staticPcs := [0x0#64, 0x3#64] }
    , { addr := 0xa#64
        insns := [[0xb8#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8], [0xc3#8]]
        staticPcs := [0xa#64, 0xf#64] }
    , { addr := 0x10#64
        insns := [[0xb8#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8], [0xc3#8]]
        staticPcs := [0x10#64, 0x15#64] } ]

@[expose] def wave3SwitchL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := []
        term := .switch 5 [(1, []), (2, [])] none }
    , { params := []
        ops := [.pure (.const .w64 1#64) []]
        term := .ret [0] }
    , { params := []
        ops := [.pure (.const .w64 2#64) []]
        term := .ret [0] } ]

@[expose] def wave3SwitchCert : X86AtomCert where
  atom := wave3SwitchAtom
  l1Fn := wave3SwitchL1Fn
  l2Fn := raiseFn .erased wave3SwitchL1Fn {}
  l2Hints := {}
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := wave3SwitchMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9], [], []]
  blkFrames := [{}, {}, {}]
  switchSites :=
    [ { insnOff := 3, relocOff := 6, nextOff := 10, target := .sym "w3_jt" false, addend := 0,
        armOffs := [10, 16] } ]

theorem wave3SwitchCert_ok (lm : LeakModel) : checkX86AtomCert wave3SwitchCert lm = true := by
  cases lm <;> decide +kernel

theorem wave3SwitchCert_lower
    {runCfg : X86.RunCfg} {lm : LeakModel} [IsErasedLeakModel lm] {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg lm tls ctx pl envCtx calleeStack wave3SwitchCert) :
    X86LowerCert runCfg (pl.atomAddr wave3SwitchAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 lm tls
      wave3SwitchCert.toMidFn :=
  x86LowerCert_of_check_ext lookup_ccSysv6_ext (wave3SwitchCert_ok lm) hEnv

/-- Exercises relocated extended disp32 memory ops (`pc32DispExt` store/RMW-ALU/SIMD-load),
    non-PIE `abs32sMovMemImm`, and GOT data-reference load (`isGot := true`). -/
@[expose] def wave3RelocExtAtom : CodeAtom where
  id := ⟨"test.o", 75⟩
  debugName := "wave3_reloc_ext"
  bytes :=
    [ 0x48#8, 0x89#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x01#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x8b#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0xf3#8, 0x0f#8, 0x6f#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0xf3#8, 0x0f#8, 0x7f#8, 0x06#8,
      0x48#8, 0x89#8, 0xc8#8, 0xc3#8 ]
  align := 16
  relocs :=
    [ { offset := 3, kind := .pc32, target := .sym "g_u64" false, addend := (-4) }
    , { offset := 10, kind := .pc32, target := .sym "g_u64" false, addend := (-4) }
    , { offset := 17, kind := .abs32s, target := .sym "g_sym" false, addend := 0 }
    , { offset := 24, kind := .rexGotpcrelx, target := .sym "g_got" false, addend := (-4) }
    , { offset := 32, kind := .pc32, target := .sym "g_vec" false, addend := (-4) } ]

@[expose] def wave3RelocExtMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x48#8, 0x89#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x01#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0xc7#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x8b#8, 0x0d#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0xf3#8, 0x0f#8, 0x6f#8, 0x05#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0xf3#8, 0x0f#8, 0x7f#8, 0x06#8]
          , [0x48#8, 0x89#8, 0xc8#8], [0xc3#8] ]
        staticPcs := [0x0#64, 0x7#64, 0xe#64, 0x15#64, 0x1c#64, 0x24#64, 0x28#64, 0x2b#64] } ]

@[expose] def wave3RelocExtL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [.pure (.symAddr 1 0) [], .store .w64 0 6,
           .pure (.symAddr 1 0) [], .rmwAtm .add .w64 .seqCst 0 7,
           .pure (.bin .add .w64) [0, 8], .pure (.const .w64 0x0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
           .pure (.ovf .addU .w64) [4, 12], .pure (.ovf .addS .w64) [5, 13],
           .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]] ++
          baseDispOps 0x0#64 16 ++
          [.pure (.symAddr 2 0) [], .store .w64 1 0,
           .pure (.symAddr 3 0) [], .pure (.symAddr 4 0) [], .load .w128 0] ++
          sseStore128UnalignedOps 0x0#64 21 0
        term := .ret [4] } ]

@[expose] def wave3RelocExtCert : X86AtomCert where
  atom := wave3RelocExtAtom
  l1Fn := wave3RelocExtL1Fn
  l2Fn := raiseFn .erased wave3RelocExtL1Fn {}
  l2Hints := {}
  dataRefs :=
    [ { insnOff := 0, relocOff := 3, nextOff := 7, target := .sym "g_u64" false, addend := (-4), symId := 1, isGot := false, kind := .pc32DispExt }
    , { insnOff := 7, relocOff := 10, nextOff := 14, target := .sym "g_u64" false, addend := (-4), symId := 1, isGot := false, kind := .pc32DispExt }
    , { insnOff := 14, relocOff := 17, nextOff := 21, target := .sym "g_sym" false, addend := 0, symId := 2, isGot := false, kind := .abs32sMovMemImm }
    , { insnOff := 21, relocOff := 24, nextOff := 28, target := .sym "g_got" false, addend := (-4), symId := 3, isGot := true }
    , { insnOff := 28, relocOff := 32, nextOff := 36, target := .sym "g_vec" false, addend := (-4), symId := 4, isGot := false, kind := .pc32DispExt } ]
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := wave3RelocExtMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave3RelocExtCert_ok : checkX86AtomCert wave3RelocExtCert .erased = true := by
  decide +kernel

theorem wave3RelocExtCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack wave3RelocExtCert) :
    X86LowerCert runCfg (pl.atomAddr wave3RelocExtAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 .erased tls
      wave3RelocExtCert.toMidFn :=
  x86LowerCert_of_check_ext lookup_ccSysv6_ext wave3RelocExtCert_ok hEnv

/-- Exercises SSE/SIMD Wave 3 instructions: `movqToXmm`, `pshufd`, `pslld`, `pcmpeqb` self-ones,
    `paddq`, `pxor` mem, `movqXmm` store, and `movqFromXmm`. -/
@[expose] def wave3SimdMixAtom : CodeAtom where
  id := ⟨"test.o", 76⟩
  debugName := "wave3_simd_mix"
  bytes :=
    [ 0x66#8, 0x48#8, 0x0f#8, 0x6e#8, 0xc7#8,
      0x66#8, 0x0f#8, 0x70#8, 0xc0#8, 0x44#8,
      0x66#8, 0x0f#8, 0x72#8, 0xf0#8, 0x01#8,
      0x66#8, 0x0f#8, 0x74#8, 0xc9#8,
      0x66#8, 0x0f#8, 0xd4#8, 0xc1#8,
      0x66#8, 0x0f#8, 0xef#8, 0x06#8,
      0x66#8, 0x0f#8, 0xd6#8, 0x02#8,
      0x66#8, 0x48#8, 0x0f#8, 0x7e#8, 0xc0#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave3SimdMixMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x66#8, 0x48#8, 0x0f#8, 0x6e#8, 0xc7#8]
          , [0x66#8, 0x0f#8, 0x70#8, 0xc0#8, 0x44#8]
          , [0x66#8, 0x0f#8, 0x72#8, 0xf0#8, 0x01#8]
          , [0x66#8, 0x0f#8, 0x74#8, 0xc9#8]
          , [0x66#8, 0x0f#8, 0xd4#8, 0xc1#8]
          , [0x66#8, 0x0f#8, 0xef#8, 0x06#8]
          , [0x66#8, 0x0f#8, 0xd6#8, 0x02#8]
          , [0x66#8, 0x48#8, 0x0f#8, 0x7e#8, 0xc0#8], [0xc3#8] ]
        staticPcs := [0x0#64, 0x5#64, 0xa#64, 0xf#64, 0x13#64, 0x17#64, 0x1b#64, 0x1f#64, 0x24#64] } ]

@[expose] def wave3SimdMixL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [.isaRaw rawZext64ToV128 [5],
           .pure (.const .w8 0x44#8) [], .isaRaw rawSsePshufd [1, 0],
           .pure (.const .w64 0x1#64) [], .isaRaw rawSsePslld [1, 0],
           .pure (.const128 (~~~0#128)) [],
           .isaRaw rawSsePaddq [1, 0]] ++
          baseDispOps 0x0#64 11 ++
          [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
           .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
           .assert 0, .load .w128 4, .isaRaw rawPxor [7, 0]] ++
          baseDispOps 0x0#64 18 ++
          [.isaRaw rawTruncV128To64 [2], .store .w64 1 0, .pure (.trunc .w64 .w64) [3]]
        term := .ret [0] } ]

@[expose] def wave3SimdMixL2Hints : L2Hints :=
  { rawTable :=
      [ { id := rawPxor, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePaddq, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePshufd, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawSsePslld, eff := .pureDet, timing := .ditSafe, retTys := [.v128] }
      , { id := rawTruncV128To64, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] }
      , { id := rawZext64ToV128, eff := .pureDet, timing := .ditSafe, retTys := [.v128] } ]
    storeCoalesceEnabled := true }

@[expose] def wave3SimdMixCert : X86AtomCert where
  atom := wave3SimdMixAtom
  l1Fn := wave3SimdMixL1Fn
  l2Fn := raiseFn .erased wave3SimdMixL1Fn wave3SimdMixL2Hints
  l2Hints := wave3SimdMixL2Hints
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := wave3SimdMixMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave3SimdMixCert_ok : checkX86AtomCert wave3SimdMixCert .erased = true := by
  decide +kernel

theorem wave3SimdMixCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave3SimdMixAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave3SimdMixAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 .erased tls
      wave3SimdMixCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 wave3SimdMixCert_ok
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-- Exercises atomic / `LOCK`-prefixed memory ops: `lock add`, `lock inc`, `lock cmpxchg`, and `xchgMem`. -/
@[expose] def wave3AtomicsAtom : CodeAtom where
  id := ⟨"test.o", 77⟩
  debugName := "wave3_atomics"
  bytes :=
    [ 0xf0#8, 0x48#8, 0x01#8, 0x37#8,
      0xf0#8, 0x48#8, 0xff#8, 0x07#8,
      0x48#8, 0x89#8, 0xd0#8,
      0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0f#8,
      0x48#8, 0x87#8, 0x07#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave3AtomicsMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0xf0#8, 0x48#8, 0x01#8, 0x37#8], [0xf0#8, 0x48#8, 0xff#8, 0x07#8]
          , [0x48#8, 0x89#8, 0xd0#8], [0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x0f#8]
          , [0x48#8, 0x87#8, 0x07#8], [0xc3#8] ]
        staticPcs := [0x0#64, 0x4#64, 0x8#64, 0xb#64, 0x10#64, 0x13#64] } ]

@[expose] def wave3AtomicsL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          baseDispOps 0x0#64 5 ++
          [.rmwAtm .add .w64 .seqCst 0 6,
           .pure (.bin .add .w64) [0, 7], .pure (.const .w64 0x0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
           .pure (.ovf .addU .w64) [4, 11], .pure (.ovf .addS .w64) [5, 12],
           .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]] ++
          baseDispOps 0x0#64 16 ++
          [.pure (.const .w64 0x1#64) [], .rmwAtm .add .w64 .seqCst 1 0,
           .pure (.bin .add .w64) [0, 1], .pure (.const .w64 0x0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
           .pure (.ovf .addU .w64) [4, 5], .pure (.ovf .addS .w64) [5, 6],
           .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]] ++
          baseDispOps 0x0#64 28 ++
          [.casAtm .w64 .seqCst .seqCst 0 28 27,
           .pure (.bin .sub .w64) [29, 0], .pure (.const .w64 0x0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
           .pure (.ovf .subU .w64) [33, 4], .pure (.ovf .subS .w64) [34, 5],
           .pure (.trunc .w64 .w8) [5], .pure .parity8 [0],
           .pure (.select (.int .w64)) [5, 37, 8]] ++
          baseDispOps 0x0#64 40 ++ [.rmwAtm .xchg .w64 .seqCst 0 2]
        term := .ret [0] } ]

@[expose] def wave3AtomicsCert : X86AtomCert where
  atom := wave3AtomicsAtom
  l1Fn := wave3AtomicsL1Fn
  l2Fn := raiseFn .erased wave3AtomicsL1Fn {}
  l2Hints := {}
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := wave3AtomicsMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]]
  blkFrames := [{}]

theorem wave3AtomicsCert_ok : checkX86AtomCert wave3AtomicsCert .erased = true := by
  decide +kernel

theorem wave3AtomicsCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded wave3AtomicsAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    X86LowerCert runCfg (pl.atomAddr wave3AtomicsAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 0 .erased tls
      wave3AtomicsCert.toMidFn :=
  x86LowerCert_of_check lookup_ccSysv6 wave3AtomicsCert_ok
    (X86AtomEnvOk.leaf (calleeStack := calleeStack) hCode rfl rfl hNoExt)

/-! ### Wave 4 Lowering Certificate Regression Tests -/

/-- Exercises Upgrade 1 (`tailAlloca := true`): tail call after full alloca teardown (`sub rsp, 24`,
    `[rsp+8]` spill on non-tail branch, `add rsp, 24; jmp tail_fn` on tail branch). -/
@[expose] def wave4TailAllocaAtom : CodeAtom where
  id := ⟨"test.o", 80⟩
  debugName := "wave4_tail_alloca"
  bytes :=
    [ 0x48#8, 0x83#8, 0xec#8, 0x18#8,
      0x48#8, 0x85#8, 0xff#8,
      0x75#8, 0x09#8,
      0x48#8, 0x83#8, 0xc4#8, 0x18#8,
      0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8,
      0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8,
      0x48#8, 0x83#8, 0xc4#8, 0x18#8, 0xc3#8 ]
  align := 16
  relocs :=
    [ { offset := 14, kind := .plt32, target := .sym "tail_fn" false, addend := (-4) } ]

@[expose] def wave4TailAllocaMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x83#8, 0xec#8, 0x18#8], [0x48#8, 0x85#8, 0xff#8], [0x75#8, 0x09#8]]
        staticPcs := [0x0#64, 0x4#64, 0x7#64] }
    , { addr := 0x9#64
        insns := [[0x48#8, 0x83#8, 0xc4#8, 0x18#8], [0xe9#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]]
        staticPcs := [0x9#64, 0xd#64] }
    , { addr := 0x12#64
        insns :=
          [ [0x48#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8]
          , [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8]
          , [0x48#8, 0x83#8, 0xc4#8, 0x18#8], [0xc3#8] ]
        staticPcs := [0x12#64, 0x17#64, 0x1c#64, 0x20#64] } ]

@[expose] def wave4TailAllocaL1Fn : V4Fn where
  cc := ccSysv6
  allocas := [{ size := 24, align := 8 }]
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := testReg64Reg64Ops 5 5 ++ [.pure .boolNot [5]]
        term := .condBr 0 2 [14] 1 [12, 13, 14, 15, 11, 10] }
    , { params := List.replicate 6 (.int .w64)
        ops := []
        term := .tailCall 1 ccSysv6 [2, 3, 4, 5, 1, 0] }
    , { params := [.int .w64]
        ops :=
          [ .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [1, 0]
          , .store .w64 0 3
          , .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x8#64) [], .pure (.bin .add .w64) [1, 0]
          , .load .w64 0 ]
        term := .ret [0] } ]

@[expose] def wave4TailAllocaCert : X86AtomCert where
  atom := wave4TailAllocaAtom
  l1Fn := wave4TailAllocaL1Fn
  l2Fn := raiseFn .erased wave4TailAllocaL1Fn {}
  l2Hints := {}
  callees :=
    [ { insnOff := 13, relocOff := 14, nextOff := 18, target := .sym "tail_fn" false, addend := (-4),
        symId := 1, ccId := ccSysv6, isTail := true } ]
  stackNeed := 32
  frameSize := 24
  ccId := ccSysv6
  machCfg := wave4TailAllocaMachCfg
  blkParamLocs :=
    [ [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
    , [.gpr .rcx, .gpr .rdx, .gpr .rsi, .gpr .rdi, .gpr .r8, .gpr .r9]
    , [.gpr .rsi] ]
  blkFrames := [{}, { frameBytes := 24 }, { frameBytes := 24 }]
  tailAlloca := true

theorem wave4TailAllocaCert_ok : checkX86AtomCertTailAlloca wave4TailAllocaCert .erased = true := by
  decide +kernel

/-- Exercises Upgrade 6: `X86AtomCert.abPred` exposes `ab 0 ≠ 0#64` whenever `frameSize < stackNeed`. -/
theorem wave4TailAlloca_abPred_nonNull (ab : AllocaId → BitVec 64)
    (hAb : wave4TailAllocaCert.abPred ab) :
    (ab 0).toNat % 16 = 0 ∧ ab 0 ≠ 0#64 := by
  dsimp only [X86AtomCert.abPred, wave4TailAllocaCert, certAllocaSize, wave4TailAllocaL1Fn] at hAb
  rcases hAb with h0 | ⟨hAlign, hNonNull⟩
  · cases h0
  · refine ⟨?_, hNonNull (Or.inl (by omega))⟩
    have h32 : BitVec.ofNat 64 (24 + 8) = 32#64 := rfl
    rw [h32] at hAlign
    bv_omega

theorem wave4TailAllocaCert_lower
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    {envCtx : (AllocaId → BitVec 64) → ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvTailAllocaOk runCfg .erased tls ctx pl envCtx calleeStack wave4TailAllocaCert) :
    LowerCertTailAlloca runCfg (pl.atomAddr wave4TailAllocaAtom.id) ctx envCtx
      (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) 32 .erased tls
      wave4TailAllocaCert.abPred wave4TailAllocaCert.l2Fn :=
  x86LowerCert_of_check_tailAlloca lookup_ccSysv6_ext wave4TailAllocaCert_ok hEnv

/-- Exercises Upgrades 2, 3, 5a, and 5b: unbound scratch `push rax` + alloca `pop rcx`,
    unbound `mov al, 1`, memory-destination `shr byte ptr [rcx], 1`, and non-relocated self `call 0`. -/
@[expose] def wave4PushMovShiftSelfAtom : CodeAtom where
  id := ⟨"test.o", 81⟩
  debugName := "wave4_push_mov_shift_self"
  bytes :=
    [ 0x50#8,
      0x48#8, 0x89#8, 0x3c#8, 0x24#8,
      0xb0#8, 0x01#8,
      0xd0#8, 0x29#8,
      0x48#8, 0x85#8, 0xff#8,
      0x74#8, 0x09#8,
      0x48#8, 0x83#8, 0xef#8, 0x01#8,
      0xe8#8, 0xe9#8, 0xff#8, 0xff#8, 0xff#8,
      0x59#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave4PushMovShiftSelfMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x50#8], [0x48#8, 0x89#8, 0x3c#8, 0x24#8], [0xb0#8, 0x01#8], [0xd0#8, 0x29#8]
          , [0x48#8, 0x85#8, 0xff#8], [0x74#8, 0x09#8] ]
        staticPcs := [0x0#64, 0x1#64, 0x5#64, 0x7#64, 0x9#64, 0xc#64] }
    , { addr := 0xe#64
        insns := [[0x48#8, 0x83#8, 0xef#8, 0x01#8], [0xe8#8, 0xe9#8, 0xff#8, 0xff#8, 0xff#8]]
        staticPcs := [0xe#64, 0x12#64] }
    , { addr := 0x17#64
        insns := [[0x59#8], [0xc3#8]]
        staticPcs := [0x17#64, 0x18#64] } ]

@[expose] def wave4PushMovShiftSelfL1Fn : V4Fn where
  cc := ccSysv6
  allocas := [{ size := 8, align := 8 }]
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops :=
          [.undef (.int .w64), .pure (.allocaAddr 0 0) [], .store .w64 0 1,
           .pure (.allocaAddr 0 0) [], .pure (.const .w64 0#64) [],
           .pure (.bin .add .w64) [1, 0], .store .w64 0 10,
           .undef (.int .w64)] ++ movReg8ImmOps 0 0x01#8 ++
          baseDispOps 0x0#64 10 ++ [.load .w8 0] ++
          (shiftImmArithCoreOps .shr .w8 0 1).1 ++
          [.casAtm .w8 .seqCst .seqCst 13 12 10, .pure (.cmp .eq .w8) [0, 13], .assert 0] ++
          testReg64Reg64Ops 30 30
        term := .condBr 5 2 [26] 1 [36, 37, 38, 39, 35, 34] }
    , { params := List.replicate 6 (.int .w64)
        ops := alu64ImmArithOps .sub .subU .subS 2 0x1#64 ++ [.call 1 ccSysv6 [7, 12, 13, 14, 10, 9]]
        term := .br 2 [0] }
    , { params := [.int .w64]
        ops := [.pure (.allocaAddr 0 0) [], .load .w64 0]
        term := .ret [2] } ]

@[expose] def wave4PushMovShiftSelfCert : X86AtomCert where
  atom := wave4PushMovShiftSelfAtom
  l1Fn := wave4PushMovShiftSelfL1Fn
  l2Fn := raiseFn .erased wave4PushMovShiftSelfL1Fn {}
  l2Hints := {}
  callees :=
    [ { insnOff := 18, relocOff := 19, nextOff := 23, target := .atom wave4PushMovShiftSelfAtom.id 0,
        addend := (-4), symId := 1, ccId := ccSysv6, isTail := false } ]
  stackNeed := 16
  frameSize := 8
  ccId := ccSysv6
  machCfg := wave4PushMovShiftSelfMachCfg
  blkParamLocs :=
    [ [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
    , [.gpr .rcx, .gpr .rdx, .gpr .rsi, .gpr .rdi, .gpr .r8, .gpr .r9]
    , [.gpr .rax] ]
  blkFrames := [{}, { frameBytes := 8 }, { frameBytes := 8 }]

theorem wave4PushMovShiftSelfCert_ok : checkX86AtomCert wave4PushMovShiftSelfCert .erased = true := by
  decide +kernel

/-- Exercises Upgrade 4: guarded-path live reg (`r10` defined only on fallthrough arm of `jcc`,
    materialized via `.undef` on the taken branch edge to the merge block). -/
@[expose] def wave4EdgeUndefAtom : CodeAtom where
  id := ⟨"test.o", 82⟩
  debugName := "wave4_edge_undef"
  bytes :=
    [ 0x48#8, 0x85#8, 0xff#8,
      0x74#8, 0x05#8,
      0x49#8, 0x89#8, 0xf2#8,
      0xeb#8, 0x00#8,
      0x4c#8, 0x89#8, 0xd0#8, 0xc3#8 ]
  align := 16
  relocs := []

@[expose] def wave4EdgeUndefMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns := [[0x48#8, 0x85#8, 0xff#8], [0x74#8, 0x05#8]]
        staticPcs := [0x0#64, 0x3#64] }
    , { addr := 0x5#64
        insns := [[0x49#8, 0x89#8, 0xf2#8], [0xeb#8, 0x00#8]]
        staticPcs := [0x5#64, 0x8#64] }
    , { addr := 0xa#64
        insns := [[0x4c#8, 0x89#8, 0xd0#8], [0xc3#8]]
        staticPcs := [0xa#64, 0xd#64] } ]

@[expose] def wave4EdgeUndefL1Fn : V4Fn where
  cc := ccSysv6
  entry := 0
  blocks :=
    [ { params := List.replicate 6 (.int .w64)
        ops := testReg64Reg64Ops 5 5 ++ [.undef (.int .w64)]
        term := .condBr 6 2 [0] 1 [14] }
    , { params := [.int .w64]
        ops := []
        term := .br 2 [0] }
    , { params := [.int .w64]
        ops := []
        term := .ret [0] } ]

@[expose] def wave4EdgeUndefCert : X86AtomCert where
  atom := wave4EdgeUndefAtom
  l1Fn := wave4EdgeUndefL1Fn
  l2Fn := raiseFn .erased wave4EdgeUndefL1Fn {}
  l2Hints := {}
  stackNeed := 0
  frameSize := 0
  ccId := ccSysv6
  machCfg := wave4EdgeUndefMachCfg
  blkParamLocs := [[.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9], [.gpr .rsi], [.gpr .r10]]
  blkFrames := [{}, {}, {}]

theorem wave4EdgeUndefCert_ok : checkX86AtomCert wave4EdgeUndefCert .erased = true := by
  decide +kernel

/-- Exercises relocated `call qword ptr [rdi + dispatch_tbl + 8]` (`X86DataRefKind.abs32sCallInd`)
    and `x86LowerCert_of_check_ext_sp` (`LowerCertSp` exposing `ab 0 = rsp - frameSize`). -/
@[expose] def callIndAbs32sAtom : CodeAtom where
  id := ⟨"test.o", 83⟩
  debugName := "call_ind_abs32s"
  bytes :=
    [ 0x48#8, 0x83#8, 0xEC#8, 0x08#8,
      0xFF#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x48#8, 0x83#8, 0xC4#8, 0x08#8,
      0xC3#8 ]
  align := 16
  relocs :=
    [ { offset := 6
        kind := .abs32s
        target := .sym "dispatch_tbl" false
        addend := 8 } ]

@[expose] def callIndAbs32sMachCfg : MachCFG (List (BitVec 8)) where
  entry := 0
  blocks :=
    [ { addr := 0x0#64
        insns :=
          [ [0x48#8, 0x83#8, 0xEC#8, 0x08#8]
          , [0xFF#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
          , [0x48#8, 0x83#8, 0xC4#8, 0x08#8]
          , [0xC3#8] ]
        staticPcs := [0x0#64, 0x4#64, 0xA#64, 0xE#64] } ]

@[expose] def callIndAbs32sL1Fn : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops :=
          [ .pure (.symAddr 7 0) []
          , .pure (.bin .add .w64) [2, 0]
          , .load .w64 0
          , .callInd 0 ccSysv2 [4, 3] ]
        term := .ret [0] } ]

@[expose] def callIndAbs32sCert : X86AtomCert where
  atom := callIndAbs32sAtom
  l1Fn := callIndAbs32sL1Fn
  l2Fn := raiseFn .erased callIndAbs32sL1Fn {}
  l2Hints := {}
  stackNeed := 16
  frameSize := 8
  ccId := ccSysv2
  machCfg := callIndAbs32sMachCfg
  dataRefs :=
    [ { insnOff := 4, relocOff := 6, nextOff := 10, target := .sym "dispatch_tbl" false
        addend := 8, symId := 7, kind := .abs32sCallInd } ]
  hasCallInd := true
  blkParamLocs := [[.gpr .rdi, .gpr .rsi]]
  blkFrames := [{}]

theorem callIndAbs32sCert_ok : checkX86AtomCert callIndAbs32sCert .erased = true := by
  decide +kernel

theorem callIndAbs32sCert_lower_sp
    {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {pl : LinkPlacement} {envCtx : ProofLib.X86.V4.X86EnvCtx} {calleeStack : SymId → Nat}
    (hEnv : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack callIndAbs32sCert) :
    LowerCertSp runCfg (pl.atomAddr callIndAbs32sAtom.id) ctx envCtx
      sysv2Cc 16 8 .erased tls callIndAbs32sCert.abPred
      callIndAbs32sCert.l2Fn :=
  x86LowerCert_of_check_ext_sp (cc := sysv2Cc) rfl callIndAbs32sCert_ok hEnv

end

end ProofLib.X86.Testing.LoweringCertTests
