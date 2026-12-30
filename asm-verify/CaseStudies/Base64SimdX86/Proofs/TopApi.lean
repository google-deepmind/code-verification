/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Top
public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import CaseStudies.Base64SimdX86.Proofs.ElfCarve
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
import CaseStudies.Base64SimdX86.Generated.Base64X86TopCerts
import CaseStudies.Base64SimdX86.Proofs.CodecChoose
import CaseStudies.Base64SimdX86.Proofs.DataTables
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

/-!
# Top-Level x86-64 Library API Proofs (`CaseStudies.Base64SimdX86.Proofs.TopApi`)

Placement-generic `FnSpecAt` proofs for:
1. `codec_choose` (`codec_choose_fnSpecAt`, wrapping `CodecChoose.codec_choose_reaches`);
2. `base64_encode` (`base64_encode_fnSpecAt`, parameterized over an abstract selected
   stream-encoder `FnSpecAt` at `ElfCarve.selectedEncAddr pl c`);
3. `base64_decode` (`base64_decode_fnSpecAt`, parameterized over an abstract selected
   stream-decoder `FnSpecAt` at `ElfCarve.selectedDecAddr pl c`).
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.TopApi

open AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open ProofLib.X86.Program _root_.X86.ObjLink
open CaseStudies.Base64SimdX86 CaseStudies.Base64SimdX86.Base64 CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Proofs CaseStudies.Base64SimdX86.Proofs.ElfCarve
open CaseStudies.Base64SimdX86.Proofs.CodecChoose CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Generated.Base64X86TopCerts
open scoped X86.SepNotation

public section

/-! ## 1. `codec_choose` Contract & `FnSpecAt` Wrapper -/

/-- `FnSpec` contract for `codec_choose(struct codec *codec, int flags)` with `flags & 0x1ff = 0`
    under `base64Sysv6CC` (`ccSysv6`, `stackNeed := 8`). -/
@[expose] def codecChooseFnSpec (pl : LinkPlacement) (c : X86.CpuProfile)
    (codecPtr : BitVec 64) (oldBytes : List (BitVec 8)) : FnSpec where
  cc := base64Sysv6CC
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜∃ flags64 : BitVec 64,
          args.take 2 = [.int .w64 codecPtr, .int .w64 flags64] ∧
          (flags64.truncate 32 &&& 0x1ff#32) = 0#32 ∧
          oldBytes.length = 16⌝ ∗
        X86.cpuOwn c ∗
        X86.ptsTo codecPtr .full oldBytes
      post := fun _ rets =>
        ⌜∃ rv : BitVec 64, rets = [.int .w64 rv]⌝ ∗
        X86.cpuOwn c ∗
        X86.ptsTo codecPtr .full
          (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c) ++
           AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c)) }
  stackNeed := 8

private theorem sysvPreserved_of_codecChoosePreserved {rb rb' : X86.X86Regs}
    (h : CodecChoosePreserved rb rb') :
    SysvPreserved base64Sysv6CC rb rb' := by
  refine ⟨h.1, h.2.1, fun loc hloc => ?_⟩
  simp only [base64Sysv6CC, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil,
    or_false] at hloc
  rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (Val.int .w64) h.2.2.1
  · exact congrArg (Val.int .w64) h.2.2.2.1
  · exact congrArg (Val.int .w64) h.2.2.2.2.1
  · exact congrArg (Val.int .w64) h.2.2.2.2.2.1
  · exact congrArg (Val.int .w64) h.2.2.2.2.2.2.1
  · exact congrArg (Val.int .w64) h.2.2.2.2.2.2.2.1

/-- Machine `FnSpecAt` proof for `codec_choose`, wrapping `CodecChoose.codec_choose_reaches`. -/
theorem codec_choose_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile} {codecPtr : BitVec 64} {oldBytes : List (BitVec 8)}
    (hLoaded : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid) :
    FnSpecAt runCfg (pl.atomAddr codec_chooseAtom.id) ctx
      (codecChooseFnSpec pl c codecPtr oldBytes) := by
  intro rb retAddr cap _hsp _hdf hcap
  dsimp only [codecChooseFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
    (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜∃ flags64 : BitVec 64,
        (readCallConvArgs base64Sysv6CC rb).take 2 = [.int .w64 codecPtr, .int .w64 flags64] ∧
        (flags64.truncate 32 &&& 0x1ff#32) = 0#32 ∧
        oldBytes.length = 16⌝ ∗
      X86.cpuOwn c ∗ X86.ptsTo codecPtr .full oldBytes) ⊢
    (⌜∃ flags64 : BitVec 64,
        (readCallConvArgs base64Sysv6CC rb).take 2 = [.int .w64 codecPtr, .int .w64 flags64] ∧
        (flags64.truncate 32 &&& 0x1ff#32) = 0#32 ∧
        oldBytes.length = 16⌝ ∗
      (ctx ∗ X86.cpuOwn c ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.ptsTo codecPtr .full oldBytes))) ?_
  refine X86.Reaches.pure_left ?_
  rintro ⟨flags64, hArgs, hFlags, hLen⟩
  simp only [base64Sysv6CC, readCallConvArgs_sysv6, List.take_succ_cons, List.take_zero] at hArgs
  injection hArgs with hArg0 hRest
  injection hRest with hArg1 _
  have hRdi : rb.readReg64 .rdi = codecPtr := by injection hArg0
  have hRsi : rb.readReg64 .rsi = flags64 := by injection hArg1
  have hFlagsRsi : (rb.readReg32 .rsi &&& 0x1ff#32) = 0#32 := by
    change ((rb.readReg64 .rsi).truncate 32 &&& 0x1ff#32) = 0#32
    rw [hRsi]; exact hFlags
  have hReach := codec_choose_reaches (runCfg := runCfg) (pl := pl) (ctx := ctx) (c := c)
    (codecPtr := codecPtr) (retAddr := retAddr) (oldBytes := oldBytes) (rb0 := rb) (cap := cap)
    hLoaded hNoExt hValid hRdi hFlagsRsi hLen hcap
  refine X86.Reaches.mono_post (fun pc' => ?_) hReach
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  refine X86.pure_sepConj_intro_left (sysvPreserved_of_codecChoosePreserved hPres) ?_
  have hRet : ∃ rv : BitVec 64, readCallConvRets base64Sysv6CC rb' = [.int .w64 rv] :=
    ⟨rb'.readReg64 .rax, rfl⟩
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap) ∗
         (X86.cpuOwn c ∗ X86.ptsTo codecPtr .full
            (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c) ++
             AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))))) ?_
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hRet (X86.Entails.refl _)))
    (by sep_perm)

/-! ## 2. Top-Level `base64_encode` and `base64_decode` Contracts -/

/-- `FnSpec` contract for `base64_encode(src, srclen, out, outlen, flags)` (`flags = 0`)
    at abstract placement `pl : LinkPlacement` and CPU profile `c : X86.CpuProfile`. -/
@[expose] def base64EncodeFnSpec (pl : LinkPlacement) (c : X86.CpuProfile)
    (a : EncodeArgs) : FnSpec where
  cc := base64Sysv6CC
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜∃ (r8_64 r9_64 : BitVec 64),
          args =
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr,
             .int .w64 r8_64, .int .w64 r9_64] ∧
          r8_64.truncate 32 = 0#32 ∧
          a.srcBytes.length < 2 ^ 61 ∧
          a.outInit.length = Base64.encodedLen a.srcBytes.length⌝ ∗
        ElfCarve.codecStateX86 pl c ∗
        X86.ptsTo a.src .discarded a.srcBytes ∗
        X86.ptsTo a.out .full a.outInit ∗
        X86.ptsToU64 a.outlenPtr .full a.outlenInit
      post := fun _ _ =>
        X86.cpuOwn c ∗
        ElfCarve.codecStateX86 pl c ∗
        X86.ptsTo a.src .discarded a.srcBytes ∗
        X86.ptsTo a.out .full (Base64.encode a.srcBytes) ∗
        X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)) }
  stackNeed := encodeStackBytes

/-- `FnSpec` contract for `base64_decode(src, srclen, out, outlen, flags)` (`flags = 0`)
    at abstract placement `pl : LinkPlacement` and CPU profile `c : X86.CpuProfile`. -/
@[expose] def base64DecodeFnSpec (pl : LinkPlacement) (c : X86.CpuProfile)
    (a : DecodeArgs) : FnSpec where
  cc := base64Sysv6CC
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜∃ (r8_64 r9_64 : BitVec 64),
          args =
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr,
             .int .w64 r8_64, .int .w64 r9_64] ∧
          r8_64.truncate 32 = 0#32 ∧
          a.srcBytes.length < 2 ^ 61 ∧
          a.outInit.length = Base64.decodedBufCap a.srcBytes.length⌝ ∗
        ElfCarve.codecStateX86 pl c ∗
        X86.ptsTo a.src .discarded a.srcBytes ∗
        X86.ptsTo a.out .full a.outInit ∗
        X86.ptsToU64 a.outlenPtr .full a.outlenInit
      post := fun _ rets =>
        Option.casesOn (Base64.decode a.srcBytes)
          (∃ₛ outAfter : List (BitVec 8), ∃ₛ outlenAfter : BitVec 64,
            ⌜rets = [.int .w64 0#64] ∧
             outAfter.length = a.outInit.length⌝ ∗
            X86.cpuOwn c ∗
            ElfCarve.codecStateX86 pl c ∗
            X86.ptsTo a.src .discarded a.srcBytes ∗
            X86.ptsTo a.out .full outAfter ∗
            X86.ptsToU64 a.outlenPtr .full outlenAfter)
          (fun decoded =>
            ∃ₛ tail : List (BitVec 8),
              ⌜rets = [.int .w64 1#64] ∧
               tail.length = a.outInit.length - decoded.length⌝ ∗
              X86.cpuOwn c ∗
              ElfCarve.codecStateX86 pl c ∗
              X86.ptsTo a.src .discarded a.srcBytes ∗
              X86.ptsTo a.out .full (decoded ++ tail) ∗
              X86.ptsToU64 a.outlenPtr .full (BitVec.ofNat 64 decoded.length)) }
  stackNeed := decodeStackBytes

/-! ## 3. Shared Pure & Separation-Logic Helpers -/

private theorem replicate16_zero_eq :
    List.replicate 16 (0#8) = AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64 := by
  decide

private theorem codecStateX86_populated (pl : LinkPlacement) (c : X86.CpuProfile) :
    X86.ptsTo (pl.atomAddr codecAtom.id) .full
      (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c) ++
       AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c)) ⊢
    ElfCarve.codecStateX86 pl c := by
  unfold ElfCarve.codecStateX86
  refine X86.Entails.trans ?_ (X86.sepExists_intro
    (fun bs => ⌜ElfCarve.codecStateBytes pl c bs⌝ ∗ X86.ptsTo (pl.atomAddr codecAtomId) .full bs)
    (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c) ++
     AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c)))
  exact X86.pure_sepConj_intro_left (Or.inr rfl) (X86.Entails.refl _)

private theorem base64StateBytes_split (base : BitVec 64)
    (bytes flags : BitVec 32) (carry : BitVec 8) (pad : List (BitVec 8))
    (hpad : pad.length = 3) :
    X86.ptsTo base .full (base64StateBytes bytes flags carry pad) =
      (X86.ptsTo base .full (AsmCore.leBytes32 bytes) ∗
       X86.ptsTo (base + 4#64) .full (AsmCore.leBytes32 flags) ∗
       X86.ptsTo (base + 8#64) .full [carry] ∗
       X86.ptsTo (base + 9#64) .full pad) := by
  unfold base64StateBytes
  rw [List.append_assoc, List.append_assoc]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes32, hpad])]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes32, hpad])]
  rw [X86.ptsTo_append (by simp [hpad])]
  simp [AsmCore.leBytes32, BitVec.add_assoc]

private theorem lookup_ccSysv6_cert :
    x86CertCallConvTable.lookup ccSysv6 = some base64Sysv6CC := rfl

private theorem lookup_ccSysv6_base :
    x86CallConvTable.lookup ccSysv6 = some base64Sysv6CC := rfl

private theorem ctx_entails_emp {ctx : X86.SepProp} [X86.SepPersistent ctx] :
    ctx ⊢ X86.emp :=
  X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp ctx).symm)
    (X86.sepConj_elim_right ctx X86.emp)

private theorem ptsTo_codec_split (addr a b : BitVec 64) :
    X86.ptsTo addr .full (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) =
      (X86.ptsTo addr .full (AsmCore.leBytes64 a) ∗
       X86.ptsTo (addr + 8#64) .full (AsmCore.leBytes64 b)) := by
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; rfl

private theorem ptsTo_codec_zero_split (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 16 0#8) =
      (X86.ptsTo addr .full (AsmCore.leBytes64 0#64) ∗
       X86.ptsTo (addr + 8#64) .full (AsmCore.leBytes64 0#64)) := by
  rw [replicate16_zero_eq, ptsTo_codec_split]

private theorem wpOps_load_materialize_uninit_x86
    {P : MidProg} {ext : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {w : MemW} {addr : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    (uAddr : BitVec 64) (uLen : Nat) (R : X86.SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = uLen →
      (X86.ptsTo uAddr .full bs ∗ R) ⊢
        wpOps (progArch x86V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addr :: rest) env k) :
    (X86.ptsToUninit uAddr uLen ∗ R) ⊢
      wpOps (progArch x86V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addr :: rest) env k := by
  dsimp only [wpOps] at h ⊢
  exact wpOp_load_materialize_uninit (progArch x86V4Arch .erased P ext cfg onExit)
    ext cfg ab onExit w addr env _ uAddr uLen R h

/-! ## 4. `base64_decode_fnSpecAt` -/

private def decodeProg : MidProg :=
  MidProg.empty.add 0 base64_decodeCert.toMidFn

private def decodeEnv (pl : LinkPlacement) (ctx : X86.SepProp) [hPers : X86.SepPersistent ctx]
    (c : X86.CpuProfile) (a : DecodeArgs) : ProofLib.X86.Program.X86EnvCtx where
  symAddr
    | 0 => pl.atomAddr base64_decodeAtom.id
    | 1 => pl.atomAddr codecAtom.id + 8#64
    | 2 => pl.atomAddr codecAtom.id
    | 3 => pl.symAddr "codec_choose"
    | _ => 0#64
  calls sym ccId spec :=
    sym = 3 ∧ ccId = ccSysv6 ∧
    ∃ oldBytes : List (BitVec 8),
      spec = (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) oldBytes).spec
  callsInd targetAddr ccId spec :=
    targetAddr = ElfCarve.selectedDecAddr pl c ∧ ccId = ccSysv6 ∧
    ∃ (statePtr : BitVec 64) (statePad : List (BitVec 8)),
      spec = (streamDecodeFnSpec c statePtr a.src a.out a.outlenPtr a.srcBytes a.outInit
        statePad a.outlenInit).spec
  ctx := ctx
  ctxPers := hPers
  stackOf
    | 0 => decodeStackBytes
    | 3 => 8
    | _ => 0

private theorem decodeProg_linked
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile} {a : DecodeArgs}
    (hCodeDec : ctx ⊢ CodeAtomLoaded base64_decodeAtom pl)
    (hCodeChoose : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid)
    (hSymCodecChoose : pl.symAddr "codec_choose" = pl.atomAddr codec_chooseAtom.id)
    (hSelectedDec : ∀ statePtr outlenPtr statePad outlenInit,
      FnSpecAt runCfg (ElfCarve.selectedDecAddr pl c) ctx
        (streamDecodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit)) :
    X86ProgLinked runCfg .erased decodeProg (decodeEnv pl ctx c a) := by
  refine x86ProgLinked_single (runCfg := runCfg) (lm := .erased)
    (env := decodeEnv pl ctx c a) (sym := 0) (cc := base64Sysv6CC)
    (mf := base64_decodeCert.toMidFn) ?_ lookup_ccSysv6_base ?_
  · intro s cId cc sp hCall hLk
    rcases hCall with ⟨rfl, rfl, oldBytes, rfl⟩
    dsimp only [decodeEnv] at hLk
    rw [lookup_ccSysv6_base] at hLk; cases hLk
    change FnSpecAt runCfg (pl.symAddr "codec_choose") ctx
      (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) oldBytes)
    rw [hSymCodecChoose]
    exact codec_choose_fnSpecAt hCodeChoose hNoExt hValid
  · intro envCtx hSym hInd hCalls
    refine base64_decodeLowerCert (runCfg := runCfg) (tls := none) (ctx := ctx) (pl := pl)
      (envCtx := envCtx) (calleeStack := (decodeEnv pl ctx c a).stackOf) ?_
    refine
      { codeLoaded := hCodeDec
        noExtern := hNoExt
        calleeAddrs := ?_
        calleeSound := ?_
        calleeGotSlots := ?_
        calleeStacks := ?_
        dataRefAddrs := ?_
        dataRefGotSlots := ?_
        callIndSound := ?_
        switchTables := ?_
        cpuOk := ⟨none, trivial, ctx_entails_emp⟩ }
    · intro cal hmem
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      rw [hSym]; dsimp [decodeEnv, LinkPlacement.targetBase]; bv_omega
    · intro cal hmem cc' sp hLk hC
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [lookup_ccSysv6_cert] at hLk; cases hLk
      rw [hSym]
      exact hCalls 3 ccSysv6 base64Sysv6CC sp lookup_ccSysv6_base hC
    · intro cal hmem hGot
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; cases hGot
    · intro cal hmem
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      simp [decodeEnv, base64_decodeCert]
    · intro d hmem
      have hId : codecAtomId = codecAtom.id := rfl
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        (refine ⟨rfl, ?_⟩; rw [hSym]
         dsimp only [decodeEnv, LinkPlacement.targetBase, X86DataRefSite.effAddend]
         rw [hId]; bv_omega)
    · intro d hmem hGot
      simp only [base64_decodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> cases hGot
    · intro _ targetAddr ccId cc' sp hLk hIndC
      rw [hInd] at hIndC
      rcases hIndC with ⟨rfl, rfl, statePtr, statePad, rfl⟩
      rw [lookup_ccSysv6_cert] at hLk; cases hLk
      exact ⟨176, by decide, hSelectedDec statePtr a.outlenPtr statePad a.outlenInit⟩
    · intro sw hmem
      simp [base64_decodeCert] at hmem

/-- Placement-generic `FnSpecAt` proof for `base64_decode(..., flags = 0)`, parameterized over
    the selected stream-decoder `FnSpecAt` at `ElfCarve.selectedDecAddr pl c`. -/
theorem base64_decode_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile} {a : DecodeArgs}
    (hCodeDec : ctx ⊢ CodeAtomLoaded base64_decodeAtom pl)
    (hCodeChoose : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hCpu : ctx ⊢ X86.cpuOwn c)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid)
    (hSymCodecChoose : pl.symAddr "codec_choose" = pl.atomAddr codec_chooseAtom.id)
    (hDecNeZero : ElfCarve.selectedDecAddr pl c ≠ 0#64)
    (hSelectedDec : ∀ statePtr outlenPtr statePad outlenInit,
      FnSpecAt runCfg (ElfCarve.selectedDecAddr pl c) ctx
        (streamDecodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit)) :
    FnSpecAt runCfg (pl.atomAddr base64_decodeAtom.id) ctx
      (base64DecodeFnSpec pl c a) := by
  have hLinked := decodeProg_linked hCodeDec hCodeChoose hNoExt hValid hSymCodecChoose hSelectedDec
  change FnSpecAt runCfg ((decodeEnv pl ctx c a).symAddr 0) (decodeEnv pl ctx c a).ctx
    ((decodeEnv pl ctx c a).mkFnSpec .erased 0 base64Sysv6CC (base64DecodeFnSpec pl c a).spec)
  refine x86_fnSpec_of_midProg_ctx hLinked lookup_ccSysv6_base fun args => ?_
  dsimp only [base64DecodeFnSpec, decodeEnv]
  rw [X86.sepConj_comm ctx _, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left ?_
  rintro ⟨r8_64, r9_64, rfl, hr8, hSrcLen, hOutLen⟩
  unfold ElfCarve.codecStateX86
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun bs => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hCodec => ?_
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [12, 4, 4, 1, 3]
  prog_steps
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (ab 0 + 21#64) 3 ∗ _)) ?_
  refine wpOps_load_materialize_uninit_x86 (ab 0 + 21#64) 3 _ fun statePad hPadLen => ?_
  have hCodecId : codecAtomId = codecAtom.id := rfl
  rw [hCodecId]
  have hLeLen : ∀ v : BitVec 64, BitVec.ofNat 64 (AsmCore.leBytes64 v).length = 8#64 := fun _ => rfl
  have hFlagsZero : BitVec.zeroExtend 64 (BitVec.truncate 32 r8_64 &&& 511#32) = 0#64 := by
    rw [hr8]; rfl
  have hCpuDup : ctx ⊢ (ctx ∗ X86.cpuOwn c) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hCpu)
  have hBlock2 : ∀ (v3 : Val),
      (((X86.ptsTo (pl.atomAddr codecAtom.id) .full
            (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
          X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full
            (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗
        (X86.ptsTo a.src .discarded a.srcBytes ∗
          X86.ptsTo a.out .full a.outInit ∗
          X86.ptsToU64 a.outlenPtr .full a.outlenInit) ∗
        ctx) ∗
        ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        (X86.ptsToUninit (ab 0) 12 ∗
          X86.ptsToUninit (ab 0 + 12#64) 4 ∗
          X86.ptsToUninit (ab 0 + 16#64) 4 ∗
          X86.ptsToUninit (ab 0 + 20#64) 1 ∗
          X86.ptsTo (ab 0 + 21#64) .full statePad) ∗
        X86.emp) ⊢
      wpBlockTerm (progArch x86V4Arch .erased decodeProg (decodeEnv pl ctx c a).toV4
          (decodeEnv pl ctx c a).callCfg (fun o _ => runCfg.onExit o))
        .erased (decodeEnv pl ctx c a).toV4 (decodeEnv pl ctx c a).callCfg
        base64_decodeCert.toMidFn.fn ab
        (fun rets => |==> (midAllocaRes x86V4Arch.logic base64_decodeCert.toMidFn.fn.allocas ab ∗
          (base64DecodeFnSpec pl c a).spec.post
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr, .int .w64 r8_64, .int .w64 r9_64] rets))
        (fun rets => |==> (midAllocaRes x86V4Arch.logic base64_decodeCert.toMidFn.fn.allocas ab ∗
          (base64DecodeFnSpec pl c a).spec.post
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr, .int .w64 r8_64, .int .w64 r9_64] rets))
        (fun o _ => runCfg.onExit o)
        2
        [.int .w64 (ElfCarve.selectedDecAddr pl c), .int .w64 a.outlenPtr,
         .int .w64 (ab 0 + 64#64), v3, .int .w64 a.src, .int .w64 0#64,
         .int .w64 a.out, .int .w64 (BitVec.ofNat 64 a.srcBytes.length)] := by
    intro v3
    prog_steps
    have hStateJoin :
        (X86.ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
         X86.ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
         X86.ptsTo (ab 0 + 20#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 0#8)) ∗
         X86.ptsTo (ab 0 + 21#64) .full statePad) ⊢
        X86.ptsTo (ab 0 + 12#64) .full (base64StateBytes 0#32 0#32 0#8 statePad) := by
      rw [base64StateBytes_split (ab 0 + 12#64) 0#32 0#32 0#8 statePad hPadLen]
      simp only [BitVec.add_assoc]; exact X86.Entails.refl _
    have hIndReg : (decodeEnv pl ctx c a).toV4.callsInd (ElfCarve.selectedDecAddr pl c) ccSysv6
        (streamDecodeFnSpec c (ab 0 + 12#64) a.src a.out a.outlenPtr a.srcBytes a.outInit
          statePad a.outlenInit).spec :=
      ⟨rfl, rfl, ab 0 + 12#64, statePad, rfl⟩
    prog_ind_call hIndReg
    · refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hCpuDup) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
              X86.ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
              X86.ptsTo (ab 0 + 20#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 0#8)) ∗
              X86.ptsTo (ab 0 + 21#64) .full statePad) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hStateJoin) ?_
      dsimp only [streamDecodeFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗
              X86.ptsTo (ab 0 + 12#64) .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
              X86.ptsTo a.src .discarded a.srcBytes ∗
              X86.ptsTo a.out .full a.outInit ∗
              X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 a.outlenInit)) ∗ _)) ?_
      refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _))
      exact ⟨rfl, hSrcLen, hOutLen, hPadLen⟩
    · intro rets
      dsimp only [streamDecodeFnSpec]
      cases hDec : Base64.decode a.srcBytes with
      | some decoded =>
        dsimp only
        simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
        refine X86.sepExists_elim fun ret64 => X86.sepExists_elim fun flagsAfter =>
          X86.sepExists_elim fun carryAfter => X86.sepExists_elim fun padAfter =>
          X86.sepExists_elim fun tail => ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜rets = [Val.int W.w64 ret64] ∧ BitVec.truncate 32 ret64 = 1#32 ∧
                padAfter.length = 3 ∧ tail.length = a.outInit.length - decoded.length⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left ?_
        rintro ⟨rfl, hRet1, hPadAfter, hTailLen⟩
        rw [base64StateBytes_split (ab 0 + 12#64) 0#32 flagsAfter carryAfter padAfter hPadAfter]
        prog_steps
        dsimp only [base64DecodeFnSpec]
        rw [hDec]
        prog_reclaim
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr codecAtom.id) .full (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
                X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗ _)) ?_
        rw [← ptsTo_codec_split]
        refine X86.Entails.trans (X86.sepConj_mono_left _ (codecStateX86_populated pl c)) ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ tail)
        refine X86.pure_sepConj_intro_left ⟨?_, hTailLen⟩ ?_
        · simp only [evalCorePureOp, evalCmpPred, L2.cmpPredInvert, W.bits, hRet1]
          decide
        · dsimp only [X86.ptsToU64]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.cpuOwn c ∗ ElfCarve.codecStateX86 pl c ∗
                  X86.ptsTo a.src .discarded a.srcBytes ∗
                  X86.ptsTo a.out .full (decoded ++ tail) ∗
                  X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 decoded.length))) ∗ _)) ?_
          exact X86.sepConj_elim_left _ _
      | none =>
        dsimp only
        simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
        refine X86.sepExists_elim fun ret64 => X86.sepExists_elim fun bytesAfter =>
          X86.sepExists_elim fun flagsAfter => X86.sepExists_elim fun carryAfter =>
          X86.sepExists_elim fun padAfter => X86.sepExists_elim fun outAfter =>
          X86.sepExists_elim fun outlenAfter => ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜rets = [Val.int W.w64 ret64] ∧ (BitVec.truncate 32 ret64 = 0#32 ∨ bytesAfter ≠ 0#32) ∧
                padAfter.length = 3 ∧ outAfter.length = a.outInit.length⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left ?_
        rintro ⟨rfl, hFail, hPadAfter, hOutAfterLen⟩
        rw [base64StateBytes_split (ab 0 + 12#64) bytesAfter flagsAfter carryAfter padAfter hPadAfter]
        prog_steps
        dsimp only [base64DecodeFnSpec]
        rw [hDec]
        prog_reclaim
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr codecAtom.id) .full (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
                X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗ _)) ?_
        rw [← ptsTo_codec_split]
        refine X86.Entails.trans (X86.sepConj_mono_left _ (codecStateX86_populated pl c)) ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ outAfter)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ outlenAfter)
        refine X86.pure_sepConj_intro_left ⟨?_, hOutAfterLen⟩ ?_
        · simp only [evalCmpPred, L2.cmpPredInvert,
            W.bits, List.cons.injEq, Val.int.injEq, and_true, true_and]
          rcases hFail with h0 | hne
          · simp [h0]
          · have hb : (bytesAfter == 0#32) = false := beq_false_of_ne hne
            rw [hb]; split <;> simp_all
        · dsimp only [X86.ptsToU64]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.cpuOwn c ∗ ElfCarve.codecStateX86 pl c ∗
                  X86.ptsTo a.src .discarded a.srcBytes ∗
                  X86.ptsTo a.out .full outAfter ∗
                  X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 outlenAfter)) ∗ _)) ?_
          exact X86.sepConj_elim_left _ _
  rcases hCodec with rfl | rfl
  · rw [ptsTo_codec_zero_split]
    prog_steps
    have hCallChoose : (decodeEnv pl ctx c a).toV4.calls 3 ccSysv6
        (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) (List.replicate 16 0#8)).spec :=
      ⟨rfl, rfl, List.replicate 16 0#8, rfl⟩
    rw [← ptsTo_codec_zero_split]
    prog_ext_call hCallChoose
    · refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hCpuDup) ?_
      dsimp only [codecChooseFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗ X86.ptsTo (pl.atomAddr codecAtom.id) .full (List.replicate 16 0#8)) ∗ _)) ?_
      refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _))
      exact ⟨BitVec.zeroExtend 64 (BitVec.truncate 32 r8_64), rfl, by rw [hr8]; decide, by decide⟩
    · intro retsChoose
      conv => arg 1; dsimp only [codecChooseFnSpec]
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left ?_
      rintro ⟨rvChoose, rfl⟩
      conv => arg 1; rw [ptsTo_codec_split]
      prog_steps_block
      rw [hFlagsZero]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗ X86.cpuOwn c ∗ ctx) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_ (hBlock2 _)
      sep_perm
  · rw [ptsTo_codec_split]
    prog_steps
    prog_branch_true by simp [hr8, hDecNeZero, evalCmpPred, L2.cmpPredInvert]
    rw [hFlagsZero]
    refine X86.Entails.trans ?_ (hBlock2 _)
    sep_perm

/-! ## 5. `base64_encode_fnSpecAt` -/

private theorem zext64_eq_ofNat_trunc6 {x : BitVec 8} (hx : x.toNat < 64) :
    BitVec.zeroExtend 64 x = BitVec.ofNat 64 (BitVec.truncate 6 x).toNat := by
  bv_omega

private theorem encode_rem0_eq {src : List (BitVec 8)} (h0 : src.length % 3 = 0) :
    streamEncodePrefix src = Base64.encode src ∧
    (streamEncodePrefix src).length = Base64.encodedLen src.length := by
  have hFinal := streamEncode_final_eq_encode src
  have hRem : streamEncodeRemBytes src = 0 := h0
  rw [hRem] at hFinal
  have hSuf : streamEncodeFinalSuffix 0 (streamEncodeCarry src) = [] := rfl
  rw [hSuf, List.append_nil] at hFinal
  refine ⟨hFinal, ?_⟩
  rw [streamEncodePrefix_length, Base64.encodedLen]; omega

private theorem encode_rem1_eq {src : List (BitVec 8)} (h1 : src.length % 3 = 1) :
    streamEncodePrefix src ++ [Base64.encode6Bit ((streamEncodeCarry src).truncate 6), 0x3d#8, 0x3d#8] =
      Base64.encode src ∧
    (streamEncodePrefix src).length + 3 = Base64.encodedLen src.length := by
  have hFinal := streamEncode_final_eq_encode src
  have hRem : streamEncodeRemBytes src = 1 := h1
  rw [hRem] at hFinal
  have hSuf : streamEncodeFinalSuffix 1 (streamEncodeCarry src) =
      [Base64.encode6Bit ((streamEncodeCarry src).truncate 6), 0x3d#8, 0x3d#8] := rfl
  rw [hSuf] at hFinal
  refine ⟨hFinal, ?_⟩
  rw [streamEncodePrefix_length, Base64.encodedLen]; omega

private theorem encode_rem2_eq {src : List (BitVec 8)} (h2 : src.length % 3 = 2) :
    streamEncodePrefix src ++ [Base64.encode6Bit ((streamEncodeCarry src).truncate 6), 0x3d#8] =
      Base64.encode src ∧
    (streamEncodePrefix src).length + 2 = Base64.encodedLen src.length := by
  have hFinal := streamEncode_final_eq_encode src
  have hRem : streamEncodeRemBytes src = 2 := h2
  rw [hRem] at hFinal
  have hSuf : streamEncodeFinalSuffix 2 (streamEncodeCarry src) =
      [Base64.encode6Bit ((streamEncodeCarry src).truncate 6), 0x3d#8] := rfl
  rw [hSuf] at hFinal
  refine ⟨hFinal, ?_⟩
  rw [streamEncodePrefix_length, Base64.encodedLen]; omega

private theorem split_out_tail (out : BitVec 64) (pfx : List (BitVec 8))
    (b0 : BitVec 8) (rest : List (BitVec 8))
    (hLen : pfx.length + (1 + rest.length) ≤ 2 ^ 64) :
    X86.ptsTo out .full (pfx ++ b0 :: rest) =
      (X86.ptsTo out .full pfx ∗
       X86.ptsTo (out + BitVec.ofNat 64 pfx.length) .full [b0] ∗
       X86.ptsTo (out + BitVec.ofNat 64 pfx.length + 1#64) .full rest) := by
  rw [X86.ptsTo_append (by simp; omega)]
  have hTail :
      X86.ptsTo (out + BitVec.ofNat 64 pfx.length) .full ([b0] ++ rest) =
        (X86.ptsTo (out + BitVec.ofNat 64 pfx.length) .full [b0] ∗
         X86.ptsTo (out + BitVec.ofNat 64 pfx.length + 1#64) .full rest) := by
    rw [X86.ptsTo_append (by simp; omega)]; rfl
  exact congrArg (X86.sepConj _) hTail

private theorem val_encodeLE_add_outlen (pfxLen k outLen : Nat)
    (hEq : pfxLen + k = outLen) :
    Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 k + BitVec.ofNat 64 pfxLen)) =
      AsmCore.leBytes64 (BitVec.ofNat 64 outLen) := by
  rw [← hEq]; simp only [Val.encodeLE]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem ctx_encTable_read {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hEncTable : ctx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom pl)
    (hSymEncTable : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id)
    (carry : BitVec 8) (hCarryLt : carry.toNat < 64) :
    ctx ⊢ (ctx ∗ X86.ptsTo (pl.symAddr "base64_table_enc_6bit" + BitVec.zeroExtend 64 carry)
      .discarded [Base64.encode6Bit (carry.truncate 6)]) := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ ?_)
  rw [hSymEncTable, zext64_eq_ofNat_trunc6 hCarryLt]
  exact X86.Entails.trans hEncTable (base64_table_enc_6bit_read_ptsTo pl (carry.truncate 6))

private theorem fnSpecAt_with_ret1
    {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp} {s : FnSpec}
    (hcc : s.cc = base64Sysv6CC)
    (hOk : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      (s.withPrePost s.spec.pre
        (fun args rets => ⌜∃ rv : BitVec 64, rets = [.int .w64 rv]⌝ ∗ s.spec.post args rets)) := by
  intro rb retAddr cap hsp hdf hcap
  have hR := hOk rb retAddr cap hsp hdf hcap
  dsimp only [FnSpec.withPrePost]
  refine X86.Reaches.mono_post (fun pc' => ?_) hR
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  have hRet : ∃ rv : BitVec 64, readCallConvRets s.cc rb' = [.int .w64 rv] := by
    rw [hcc]; exact ⟨rb'.readReg64 .rax, rfl⟩
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hRet (X86.Entails.refl _)))))

private def encodeProg : MidProg :=
  MidProg.empty.add 0 base64_encodeCert.toMidFn

private def streamEncodeWithRetSpec (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64) :
    V4CallSpec X86.SepProp :=
  let base := (streamEncodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit).spec
  { cc := base.cc
    pre := base.pre
    post := fun args rets => ⌜∃ rv : BitVec 64, rets = [.int .w64 rv]⌝ ∗ base.post args rets }

private def encodeEnv (pl : LinkPlacement) (ctx : X86.SepProp) [hPers : X86.SepPersistent ctx]
    (c : X86.CpuProfile) (a : EncodeArgs) : ProofLib.X86.Program.X86EnvCtx where
  symAddr
    | 0 => pl.atomAddr base64_encodeAtom.id
    | 1 => pl.atomAddr codecAtom.id
    | 2 => pl.symAddr "codec_choose"
    | 3 => pl.symAddr "base64_table_enc_6bit"
    | _ => 0#64
  calls sym ccId spec :=
    sym = 2 ∧ ccId = ccSysv6 ∧
    ∃ oldBytes : List (BitVec 8),
      spec = (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) oldBytes).spec
  callsInd targetAddr ccId spec :=
    targetAddr = ElfCarve.selectedEncAddr pl c ∧ ccId = ccSysv6 ∧
    ∃ (statePtr outlenPtr : BitVec 64) (statePad : List (BitVec 8)) (outlenInit : BitVec 64),
      spec = streamEncodeWithRetSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit
        statePad outlenInit
  ctx := ctx
  ctxPers := hPers
  stackOf
    | 0 => encodeStackBytes
    | 2 => 8
    | _ => 0

private theorem encodeProg_linked
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile} {a : EncodeArgs}
    (hCodeEnc : ctx ⊢ CodeAtomLoaded base64_encodeAtom pl)
    (hCodeChoose : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid)
    (hSymCodecChoose : pl.symAddr "codec_choose" = pl.atomAddr codec_chooseAtom.id)
    (hSelectedEnc : ∀ statePtr outlenPtr statePad outlenInit,
      FnSpecAt runCfg (ElfCarve.selectedEncAddr pl c) ctx
        (streamEncodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit)) :
    X86ProgLinked runCfg .erased encodeProg (encodeEnv pl ctx c a) := by
  refine x86ProgLinked_single (runCfg := runCfg) (lm := .erased)
    (env := encodeEnv pl ctx c a) (sym := 0) (cc := base64Sysv6CC)
    (mf := base64_encodeCert.toMidFn) ?_ lookup_ccSysv6_base ?_
  · intro s cId cc sp hCall hLk
    rcases hCall with ⟨rfl, rfl, oldBytes, rfl⟩
    dsimp only [encodeEnv] at hLk
    rw [lookup_ccSysv6_base] at hLk; cases hLk
    change FnSpecAt runCfg (pl.symAddr "codec_choose") ctx
      (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) oldBytes)
    rw [hSymCodecChoose]
    exact codec_choose_fnSpecAt hCodeChoose hNoExt hValid
  · intro envCtx hSym hInd hCalls
    refine base64_encodeLowerCert (runCfg := runCfg) (tls := none) (ctx := ctx) (pl := pl)
      (envCtx := envCtx) (calleeStack := (encodeEnv pl ctx c a).stackOf) ?_
    refine
      { codeLoaded := hCodeEnc
        noExtern := hNoExt
        calleeAddrs := ?_
        calleeSound := ?_
        calleeGotSlots := ?_
        calleeStacks := ?_
        dataRefAddrs := ?_
        dataRefGotSlots := ?_
        callIndSound := ?_
        switchTables := ?_
        cpuOk := ⟨none, trivial, ctx_entails_emp⟩ }
    · intro cal hmem
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine ⟨rfl, ?_⟩
      rw [hSym]; dsimp [encodeEnv, LinkPlacement.targetBase]; bv_omega
    · intro cal hmem cc' sp hLk hC
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      rw [lookup_ccSysv6_cert] at hLk; cases hLk
      rw [hSym]
      exact hCalls 2 ccSysv6 base64Sysv6CC sp lookup_ccSysv6_base hC
    · intro cal hmem hGot
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; cases hGot
    · intro cal hmem
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      simp [encodeEnv, base64_encodeCert]
    · intro d hmem
      have hId : codecAtomId = codecAtom.id := rfl
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        (refine ⟨rfl, ?_⟩; rw [hSym]
         dsimp only [encodeEnv, LinkPlacement.targetBase, X86DataRefSite.effAddend]
         try rw [hId]
         bv_omega)
    · intro d hmem hGot
      simp only [base64_encodeCert, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> cases hGot
    · intro _ targetAddr ccId cc' sp hLk hIndC
      rw [hInd] at hIndC
      rcases hIndC with ⟨rfl, rfl, statePtr, outlenPtr, statePad, outlenInit, rfl⟩
      rw [lookup_ccSysv6_cert] at hLk; cases hLk
      exact ⟨48, by decide,
        fnSpecAt_with_ret1 rfl (hSelectedEnc statePtr outlenPtr statePad outlenInit)⟩
    · intro sw hmem
      simp [base64_encodeCert] at hmem

/-- Placement-generic `FnSpecAt` proof for `base64_encode(..., flags = 0)`, parameterized over
    the selected stream-encoder `FnSpecAt` at `ElfCarve.selectedEncAddr pl c`. -/
theorem base64_encode_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile} {a : EncodeArgs}
    (hCodeEnc : ctx ⊢ CodeAtomLoaded base64_encodeAtom pl)
    (hCodeChoose : ctx ⊢ CodeAtomLoaded codec_chooseAtom pl)
    (hEncTable : ctx ⊢ RODataAtomLoaded base64_table_enc_6bitAtom pl)
    (hCpu : ctx ⊢ X86.cpuOwn c)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hValid : c.Valid)
    (hSymCodecChoose : pl.symAddr "codec_choose" = pl.atomAddr codec_chooseAtom.id)
    (hSymEncTable : pl.symAddr "base64_table_enc_6bit" = pl.atomAddr base64_table_enc_6bitAtom.id)
    (hEncNeZero : ElfCarve.selectedEncAddr pl c ≠ 0#64)
    (hSelectedEnc : ∀ statePtr outlenPtr statePad outlenInit,
      FnSpecAt runCfg (ElfCarve.selectedEncAddr pl c) ctx
        (streamEncodeFnSpec c statePtr a.src a.out outlenPtr a.srcBytes a.outInit statePad outlenInit)) :
    FnSpecAt runCfg (pl.atomAddr base64_encodeAtom.id) ctx
      (base64EncodeFnSpec pl c a) := by
  have hLinked := encodeProg_linked hCodeEnc hCodeChoose hNoExt hValid hSymCodecChoose hSelectedEnc
  change FnSpecAt runCfg ((encodeEnv pl ctx c a).symAddr 0) (encodeEnv pl ctx c a).ctx
    ((encodeEnv pl ctx c a).mkFnSpec .erased 0 base64Sysv6CC (base64EncodeFnSpec pl c a).spec)
  refine x86_fnSpec_of_midProg_ctx hLinked lookup_ccSysv6_base fun args => ?_
  dsimp only [base64EncodeFnSpec, encodeEnv]
  rw [X86.sepConj_comm ctx _, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left ?_
  rintro ⟨r8_64, r9_64, rfl, hr8, hSrcLen, hOutLen⟩
  unfold ElfCarve.codecStateX86
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun bs => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hCodec => ?_
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 4, 4, 4, 1, 3]
  prog_steps
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (ab 0) 8 ∗ _)) ?_
  refine wpOps_load_materialize_uninit_x86 (ab 0) 8 _ fun outlenInitBytes hOutlenInitLen => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (ab 0 + 21#64) 3 ∗ _)) ?_
  refine wpOps_load_materialize_uninit_x86 (ab 0 + 21#64) 3 _ fun statePad hPadLen => ?_
  have hCodecId : codecAtomId = codecAtom.id := rfl
  rw [hCodecId]
  have hFlagsZero : BitVec.zeroExtend 64 (BitVec.truncate 32 r8_64 &&& 511#32) = 0#64 := by
    rw [hr8]; rfl
  have hCpuDup : ctx ⊢ (ctx ∗ X86.cpuOwn c) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hCpu)
  let outlenInit64 : BitVec 64 := AsmCore.word64OfBytesLE outlenInitBytes 0
  have hOutlenInitEq : outlenInitBytes = AsmCore.leBytes64 outlenInit64 :=
    (ProofLib.X86.V4.leBytes64_word64OfBytesLE hOutlenInitLen).symm
  have hBlock2 : ∀ (v3 : Val),
      (((X86.ptsTo (pl.atomAddr codecAtom.id) .full
            (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
          X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full
            (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗
        (X86.ptsTo a.src .discarded a.srcBytes ∗
          X86.ptsTo a.out .full a.outInit ∗
          X86.ptsToU64 a.outlenPtr .full a.outlenInit) ∗
        ctx) ∗
        ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 outlenInit64) ∗
          X86.ptsToUninit (ab 0 + 8#64) 4 ∗
          X86.ptsToUninit (ab 0 + 12#64) 4 ∗
          X86.ptsToUninit (ab 0 + 16#64) 4 ∗
          X86.ptsToUninit (ab 0 + 20#64) 1 ∗
          X86.ptsTo (ab 0 + 21#64) .full statePad) ∗
        X86.emp) ⊢
      wpBlockTerm (progArch x86V4Arch .erased encodeProg (encodeEnv pl ctx c a).toV4
          (encodeEnv pl ctx c a).callCfg (fun o _ => runCfg.onExit o))
        .erased (encodeEnv pl ctx c a).toV4 (encodeEnv pl ctx c a).callCfg
        base64_encodeCert.toMidFn.fn ab
        (fun rets => |==> (midAllocaRes x86V4Arch.logic base64_encodeCert.toMidFn.fn.allocas ab ∗
          (base64EncodeFnSpec pl c a).spec.post
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr, .int .w64 r8_64, .int .w64 r9_64] rets))
        (fun rets => |==> (midAllocaRes x86V4Arch.logic base64_encodeCert.toMidFn.fn.allocas ab ∗
          (base64EncodeFnSpec pl c a).spec.post
            [.int .w64 a.src, .int .w64 (BitVec.ofNat 64 a.srcBytes.length),
             .int .w64 a.out, .int .w64 a.outlenPtr, .int .w64 r8_64, .int .w64 r9_64] rets))
        (fun o _ => runCfg.onExit o)
        2
        [.int .w64 (ElfCarve.selectedEncAddr pl c), .int .w64 a.outlenPtr,
         .int .w64 (ab 0 + 64#64), v3, .int .w64 a.src, .int .w64 0#64,
         .int .w64 a.out, .int .w64 (BitVec.ofNat 64 a.srcBytes.length)] := by
    intro v3
    prog_steps
    have hStateJoin :
        (X86.ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
         X86.ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
         X86.ptsTo (ab 0 + 20#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 0#8)) ∗
         X86.ptsTo (ab 0 + 21#64) .full statePad) ⊢
        X86.ptsTo (ab 0 + 12#64) .full (base64StateBytes 0#32 0#32 0#8 statePad) := by
      rw [base64StateBytes_split (ab 0 + 12#64) 0#32 0#32 0#8 statePad hPadLen]
      simp only [BitVec.add_assoc]; exact X86.Entails.refl _
    have hIndReg : (encodeEnv pl ctx c a).toV4.callsInd (ElfCarve.selectedEncAddr pl c) ccSysv6
        (streamEncodeWithRetSpec c (ab 0 + 12#64) a.src a.out (ab 0) a.srcBytes a.outInit
          statePad outlenInit64) :=
      ⟨rfl, rfl, ab 0 + 12#64, ab 0, statePad, outlenInit64, rfl⟩
    prog_ind_call hIndReg
    · refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hCpuDup) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
              X86.ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) ∗
              X86.ptsTo (ab 0 + 20#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 0#8)) ∗
              X86.ptsTo (ab 0 + 21#64) .full statePad) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hStateJoin) ?_
      dsimp only [streamEncodeWithRetSpec, streamEncodeFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗
              X86.ptsTo (ab 0 + 12#64) .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
              X86.ptsTo a.src .discarded a.srcBytes ∗
              X86.ptsTo a.out .full a.outInit ∗
              X86.ptsTo (ab 0) .full (AsmCore.leBytes64 outlenInit64)) ∗ _)) ?_
      refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _))
      exact ⟨rfl, hSrcLen, hOutLen, hPadLen⟩
    · intro retsEnc
      conv => arg 1; dsimp only [streamEncodeWithRetSpec, streamEncodeFnSpec]
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left ?_
      rintro ⟨rvEnc, rfl⟩
      simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
      refine X86.sepExists_elim fun tail => X86.sepExists_elim fun carryAfter => ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜streamEncodeRemBytes a.srcBytes ≠ 0 → carryAfter = streamEncodeCarry a.srcBytes⌝ ∗
             ⌜tail.length = a.outInit.length - (streamEncodePrefix a.srcBytes).length⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun hCarryEq => ?_
      refine X86.pure_sepConj_elim_left fun hTailLen => ?_
      rw [base64StateBytes_split (ab 0 + 12#64) (BitVec.ofNat 32 (streamEncodeRemBytes a.srcBytes))
        0#32 carryAfter statePad hPadLen]
      have hPfxLenBound : (streamEncodePrefix a.srcBytes).length + 3 < 2 ^ 64 := by
        rw [streamEncodePrefix_length]; omega
      have hRA : ∀ k : Nat, L2.Fact.resolveAlias [] k = k := fun _ => rfl
      have hSym3 :
          (progArch x86V4Arch LeakModel.erased encodeProg (encodeEnv pl ctx c a).toV4
            (encodeEnv pl ctx c a).callCfg (fun o _ => runCfg.onExit o)).symAddr
            (encodeEnv pl ctx c a).toV4 3 =
          pl.symAddr "base64_table_enc_6bit" := rfl
      have hTblComm :
          BitVec.zeroExtend 64 (streamEncodeCarry a.srcBytes) + pl.symAddr "base64_table_enc_6bit" =
            pl.symAddr "base64_table_enc_6bit" + BitVec.zeroExtend 64 (streamEncodeCarry a.srcBytes) :=
        BitVec.add_comm _ _
      have hRemMod : a.srcBytes.length % 3 = 0 ∨ a.srcBytes.length % 3 = 1 ∨ a.srcBytes.length % 3 = 2 := by
        omega
      rcases hRemMod with h0 | h1 | h2
      · -- Case `rem = 0` (Block 2 → Block 3 → Block 6 → Block 7)
        have hRem0 : streamEncodeRemBytes a.srcBytes = 0 := h0
        have ⟨hEncEq, hLenEq⟩ := encode_rem0_eq h0
        have hTailNil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hRem0, hTailNil, List.append_nil, hEncEq]
        prog_steps
        prog_branch_false by decide
        prog_steps
        prog_branch_true by
          simp only [hRA, List.getD_cons_zero, List.getD_cons_succ, W.bits,
            evalCmpPred, L2.cmpPredInvert]
          decide
        prog_steps
        dsimp only [base64EncodeFnSpec, X86.ptsToU64]
        prog_reclaim
        simp only [hRA, List.getD_cons_zero, List.getD_cons_succ, dite_true]
        rw [← hEncEq, val_encodeLE_add_outlen _ 0 _ (by omega), hEncEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr codecAtom.id) .full (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
                X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗ _)) ?_
        rw [← ptsTo_codec_split]
        refine X86.Entails.trans (X86.sepConj_mono_left _ (codecStateX86_populated pl c)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.cpuOwn c ∗ ElfCarve.codecStateX86 pl c ∗
                X86.ptsTo a.src .discarded a.srcBytes ∗
                X86.ptsTo a.out .full (Base64.encode a.srcBytes) ∗
                X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)))) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _
      · -- Case `rem = 1` (Block 2 → Block 3 → Block 4 → Block 7)
        have hRem1 : streamEncodeRemBytes a.srcBytes = 1 := h1
        have ⟨hEncEq, hLenEq⟩ := encode_rem1_eq h1
        have hCarry : carryAfter = streamEncodeCarry a.srcBytes := hCarryEq (by rw [hRem1]; omega)
        have hTail3 : tail.length = 3 := by omega
        have ⟨t0, t1, t2, hTailEq⟩ : ∃ t0 t1 t2, tail = [t0, t1, t2] := by
          rcases tail with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩ <;>
            first | exact ⟨t0, t1, t2, rfl⟩ | (simp at hTail3)
        subst hTailEq
        rw [hRem1, hCarry, split_out_tail a.out _ t0 [t1, t2] (by simp; omega)]
        refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (ctx_encTable_read hEncTable hSymEncTable (streamEncodeCarry a.srcBytes)
            (streamEncodeCarry_lt_64 a.srcBytes))) ?_
        prog_steps
        prog_branch_false by decide
        prog_steps
        prog_branch_false by
          simp only [hRA, List.getD_cons_zero, List.getD_cons_succ, W.bits,
            evalCmpPred, L2.cmpPredInvert]
          decide
        prog_steps
        rw [hSym3, hTblComm]
        prog_steps
        dsimp only [base64EncodeFnSpec, X86.ptsToU64]
        prog_reclaim
        simp only [hRA, List.getD_cons_zero, List.getD_cons_succ, dite_true]
        have hPad16 : AsmCore.leBytes16 15677#16 = [0x3d#8, 0x3d#8] := by decide
        rw [hPad16, val_encodeLE_add_outlen _ 3 _ hLenEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr codecAtom.id) .full (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
                X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗ _)) ?_
        rw [← ptsTo_codec_split]
        refine X86.Entails.trans (X86.sepConj_mono_left _ (codecStateX86_populated pl c)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo a.out .full (streamEncodePrefix a.srcBytes) ∗
                X86.ptsTo (a.out + BitVec.ofNat 64 (streamEncodePrefix a.srcBytes).length) .full
                  [Base64.encode6Bit ((streamEncodeCarry a.srcBytes).truncate 6)] ∗
                X86.ptsTo (a.out + BitVec.ofNat 64 (streamEncodePrefix a.srcBytes).length + 1#64) .full
                  [0x3d#8, 0x3d#8]) ∗ _)) ?_
        rw [← split_out_tail a.out _ _ [0x3d#8, 0x3d#8] (by simp; omega), hEncEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.cpuOwn c ∗ ElfCarve.codecStateX86 pl c ∗
                X86.ptsTo a.src .discarded a.srcBytes ∗
                X86.ptsTo a.out .full (Base64.encode a.srcBytes) ∗
                X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)))) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _
      · -- Case `rem = 2` (Block 2 → Block 5 → Block 7)
        have hRem2 : streamEncodeRemBytes a.srcBytes = 2 := h2
        have ⟨hEncEq, hLenEq⟩ := encode_rem2_eq h2
        have hCarry : carryAfter = streamEncodeCarry a.srcBytes := hCarryEq (by rw [hRem2]; omega)
        have hTail2 : tail.length = 2 := by omega
        have ⟨t0, t1, hTailEq⟩ : ∃ t0 t1, tail = [t0, t1] := by
          rcases tail with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;>
            first | exact ⟨t0, t1, rfl⟩ | (simp at hTail2)
        subst hTailEq
        rw [hRem2, hCarry, split_out_tail a.out _ t0 [t1] (by simp; omega)]
        refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (ctx_encTable_read hEncTable hSymEncTable (streamEncodeCarry a.srcBytes)
            (streamEncodeCarry_lt_64 a.srcBytes))) ?_
        prog_steps
        prog_branch_true by decide
        prog_steps
        rw [hSym3, hTblComm]
        prog_steps
        dsimp only [base64EncodeFnSpec, X86.ptsToU64]
        prog_reclaim
        simp only [hRA, List.getD_cons_zero, List.getD_cons_succ, dite_true]
        rw [val_encodeLE_add_outlen _ 2 _ hLenEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr codecAtom.id) .full (AsmCore.leBytes64 (ElfCarve.selectedEncAddr pl c)) ∗
                X86.ptsTo (pl.atomAddr codecAtom.id + 8#64) .full (AsmCore.leBytes64 (ElfCarve.selectedDecAddr pl c))) ∗ _)) ?_
        rw [← ptsTo_codec_split]
        refine X86.Entails.trans (X86.sepConj_mono_left _ (codecStateX86_populated pl c)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo a.out .full (streamEncodePrefix a.srcBytes) ∗
                X86.ptsTo (a.out + BitVec.ofNat 64 (streamEncodePrefix a.srcBytes).length) .full
                  [Base64.encode6Bit ((streamEncodeCarry a.srcBytes).truncate 6)] ∗
                X86.ptsTo (a.out + BitVec.ofNat 64 (streamEncodePrefix a.srcBytes).length + 1#64) .full
                  [0x3d#8]) ∗ _)) ?_
        rw [← split_out_tail a.out _ _ [0x3d#8] (by simp; omega), hEncEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.cpuOwn c ∗ ElfCarve.codecStateX86 pl c ∗
                X86.ptsTo a.src .discarded a.srcBytes ∗
                X86.ptsTo a.out .full (Base64.encode a.srcBytes) ∗
                X86.ptsTo a.outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 (Base64.encodedLen a.srcBytes.length)))) ∗ _)) ?_
        exact X86.sepConj_elim_left _ _
  rcases hCodec with rfl | rfl
  · rw [ptsTo_codec_zero_split]
    prog_steps
    have hCallChoose : (encodeEnv pl ctx c a).toV4.calls 2 ccSysv6
        (codecChooseFnSpec pl c (pl.atomAddr codecAtom.id) (List.replicate 16 0#8)).spec :=
      ⟨rfl, rfl, List.replicate 16 0#8, rfl⟩
    rw [← ptsTo_codec_zero_split]
    prog_ext_call hCallChoose
    · refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hCpuDup) ?_
      dsimp only [codecChooseFnSpec]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗ X86.ptsTo (pl.atomAddr codecAtom.id) .full (List.replicate 16 0#8)) ∗ _)) ?_
      refine X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _))
      exact ⟨BitVec.zeroExtend 64 (BitVec.truncate 32 r8_64), rfl, by rw [hr8]; decide, by decide⟩
    · intro retsChoose
      conv => arg 1; dsimp only [codecChooseFnSpec]
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left ?_
      rintro ⟨rvChoose, rfl⟩
      conv => arg 1; rw [ptsTo_codec_split]
      prog_steps_block
      rw [hFlagsZero]
      conv => arg 1; rw [hOutlenInitEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.cpuOwn c ∗ X86.cpuOwn c ∗ ctx) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_ (hBlock2 _)
      sep_perm
  · rw [ptsTo_codec_split]
    prog_steps
    prog_branch_true by simp [hr8, hEncNeZero, evalCmpPred, L2.cmpPredInvert]
    rw [hFlagsZero]
    conv => arg 1; rw [hOutlenInitEq]
    refine X86.Entails.trans ?_ (hBlock2 _)
    sep_perm

end

end CaseStudies.Base64SimdX86.Proofs.TopApi
