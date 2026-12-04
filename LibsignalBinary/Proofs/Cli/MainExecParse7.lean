/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.MainExecParse2
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` `ValidCliArgv` & 2-Arg (`send` / `recv`) Parsing (`Cli.MainExecParse7`)

Defines `ValidCliArgv`, stack/cost helpers, and `main_parse_2arg_ok` (`mainAtom + 0x2f4 .. +0x550`)
for `send` and `recv` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse7

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open Carbon (
  SepProp SepPersistent Entails CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn
  sepExists_intro pure_sepConj_intro_left
  sepConj_mono_left sepConj_elim_left pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress parseDeviceIdBytes CliOptAddressOwn CliCallVal
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  readSavedFrame reaches_inspect_regs reaches_bupd_focus
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  cliAddressAllocLen MainCalleeDeps MainSimdPreserved mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes MainCstrBufOwn MainStrVecOwn
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props main_free_strvec_exit2)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn cliAddressOwn_to_words ParsedCallAt550 strVec_head_eq
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. `ValidCliArgv` & Shared Parse Helpers -/

/-- Well-shaped `init`, `send`, or `recv` CLI argument list (`args = inputs.argv.tail`). -/
inductive ValidCliArgv where
  | init (addrStr bundleStr : String)
  | send (addrStr : String)
  | recv (addrStr : String)

@[expose] def ValidCliArgv.rawArgs : ValidCliArgv → List String
  | .init a b => ["init", a, b]
  | .send a => ["send", a]
  | .recv a => ["recv", a]

@[expose] def ValidCliArgv.addrStr : ValidCliArgv → String
  | .init a _ => a
  | .send a => a
  | .recv a => a

@[expose] def ValidCliArgv.addrBytes (v : ValidCliArgv) : List (BitVec 8) :=
  bytesOfString v.addrStr

@[expose] def ValidCliArgv.toCallVal (v : ValidCliArgv)
    (peerName : List (BitVec 8)) (peerDev : BitVec 8) : CliCallVal :=
  match v with
  | .init _ b => .init peerName peerDev (bytesOfString b)
  | .send _ => .send peerName peerDev
  | .recv _ => .recv peerName peerDev

theorem pairs_eq_of_len2 {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp_all

theorem pairs_eq_of_len3 {α : Type} {l : List α} (h : l.length = 3) :
    ∃ x0 x1 x2, l = [x0, x1, x2] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp_all

theorem cliAddressAllocLen_le (bs : List (BitVec 8)) :
    cliAddressAllocLen bs ≤ bs.length := by
  dsimp only [cliAddressAllocLen, parseCliAddress]
  rcases VerifiedLibraries.RustStd.Pure.findLastByte bs 0x2e#8 with _ | idx <;> dsimp only
  · exact Nat.zero_le _
  · rcases serviceIdParse uuidTryParse (bs.take idx) with _ | _ <;> dsimp only
    · exact Nat.zero_le _
    · rcases parseDeviceIdBytes (bs.drop (idx + 1)) with _ | _ <;> dsimp only
      · exact Nat.zero_le _
      · simp only [List.length_take]; omega

theorem optAllocPhysCost_le_io_step {req : Nat} (h : req ≤ FILE_CAP) :
    optAllocPhysCost req ≤ IO_STEP_PHYS := by
  by_cases h0 : req = 0
  · simp [optAllocPhysCost, h0]
  · simp [optAllocPhysCost, h0, mallocPhysCost_le_io_step h]

theorem optAllocSlotsCost_le_io_step (req : Nat) :
    optAllocSlotsCost req ≤ IO_STEP_SLOTS := by
  by_cases h0 : req = 0
  · simp [optAllocSlotsCost, h0]
  · simp [optAllocSlotsCost, h0, mallocSlotsCost_le_io_step]

theorem split_frame_parse (spF : BitVec 64) :
    ptsToUninit spF 1152 =
      (ptsToUninit spF 64 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x50#64) 8 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit (spF + 0x60#64) 344 ∗
        ptsToUninit (spF + 0x1b8#64) 32 ∗
        ptsToUninit (spF + 0x1d8#64) 680) := by
  have u1 := Carbon.ptsToUninit_add (addr := spF) (m := 64) (n := 1088) (by decide)
  have u2 := Carbon.ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 1072) (by decide)
  have u3 := Carbon.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1064) (by decide)
  have u4 := Carbon.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide)
  have u5 := Carbon.ptsToUninit_add (addr := spF + 0x60#64) (m := 344) (n := 712) (by decide)
  have u6 := Carbon.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 32) (n := 680) (by decide)
  have a2 : (spF + 0x40#64) + BitVec.ofNat 64 16 = spF + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (spF + 0x50#64) + BitVec.ofNat 64 8 = spF + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : (spF + 0x58#64) + BitVec.ofNat 64 8 = spF + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : (spF + 0x60#64) + BitVec.ofNat 64 344 = spF + 0x1b8#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : (spF + 0x1b8#64) + BitVec.ofNat 64 32 = spF + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
  rw [u1, u2, a2, u3, a3, u4, a4, u5, a5, u6, a6]

theorem join_frame_60_1056 (spF : BitVec 64) :
    ptsToUninit (spF + 0x60#64) 1056 =
      (ptsToUninit (spF + 0x60#64) 344 ∗
        ptsToUninit (spF + 0x1b8#64) 32 ∗
        ptsToUninit (spF + 0x1d8#64) 680) := by
  have u5 := Carbon.ptsToUninit_add (addr := spF + 0x60#64) (m := 344) (n := 712) (by decide)
  have u6 := Carbon.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 32) (n := 680) (by decide)
  have a5 : (spF + 0x60#64) + BitVec.ofNat 64 344 = spF + 0x1b8#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : (spF + 0x1b8#64) + BitVec.ofNat 64 32 = spF + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
  rw [u5, a5, u6, a6]

theorem optAddrNone_to_uninit32 (addr w : BitVec 64) {tail24 : List (BitVec 8)}
    (hlen : tail24.length = 24) :
    (ptsTo addr .full (leBytes64 w) ∗ ptsTo (addr + 8#64) .full tail24) ⊢
      |==> ptsToUninit addr 32 := by
  have u := Carbon.ptsToUninit_add (addr := addr) (m := 8) (n := 24) (by decide)
  rw [u, ← hlen]
  change _ ⊢ |==> (ptsToUninit addr (leBytes64 w).length ∗ ptsToUninit (addr + 8#64) tail24.length)
  sep_frame

theorem pair_u64_to_uninit32 (addr w0 w1 w2 w3 : BitVec 64) :
    (ptsTo addr .full (leBytes64 w0) ∗
      ptsTo (addr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) ∗
      ptsTo (addr + 24#64) .full (leBytes64 w3)) ⊢
      |==> ptsToUninit addr 32 := by
  have u1 := Carbon.ptsToUninit_add (addr := addr) (m := 8) (n := 24) (by decide)
  have u2 := Carbon.ptsToUninit_add (addr := addr + 8#64) (m := 16) (n := 8) (by decide)
  have a2 : (addr + 8#64) + BitVec.ofNat 64 16 = addr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [u1, u2, a2]
  change _ ⊢ |==> (ptsToUninit addr (leBytes64 w0).length ∗
    (ptsToUninit (addr + 8#64) (leBytes64 w1 ++ leBytes64 w2).length ∗
      ptsToUninit (addr + 24#64) (leBytes64 w3).length))
  sep_frame

/-! ## 2. 2-Arg (`send` / `recv`) Parsing (`mainAtom + 0x2f4 .. +0x550`) -/

set_option maxHeartbeats 400000 in
theorem main_parse_2arg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rbC : MachineRegs} {argv0Ptr cstrBufPtr strBufPtr : BitVec 64}
    (isSend : Bool) (addrStr : String)
    {pairs : List (BitVec 64 × List (BitVec 8))} {strCap physAvail slotsAvail pa1 sa1 : Nat}
    {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (h2 : pairs.length = 2)
    (h0_bs : (pairs[0]'(by omega)).2 = bytesOfString (if isSend then "send" else "recv"))
    (h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addrStr)
    (haddr_len_le : (bytesOfString addrStr).length ≤ 16384)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)
    (hphys : 4 * IO_STEP_PHYS ≤ physAvail) (hslots : 4 * IO_STEP_SLOTS ≤ slotsAvail)
    (hpa1 : physAvail - 2 * IO_STEP_PHYS ≤ pa1) (hsa1 : slotsAvail - 2 * IO_STEP_SLOTS ≤ sa1)
    (hspC : rbC.sp = rb0.sp - 1248#64) (h29C : rbC.x29 = rb0.sp - 96#64)
    (h19C : rbC.x19 = cstrBufPtr) (h20C : rbC.x20 = strBufPtr)
    (h21C : rbC.x21 = BitVec.ofNat 64 pairs.length) (h23C : rbC.x23 = BitVec.ofNat 64 strCap)
    (h24C : rbC.x24 = BitVec.ofNat 64 pairs.length) (hsimdC : MainSimdPreserved rb0 rbC)
    (hnone : parseCliAddress uuidTryParse (bytesOfString addrStr) = none →
      ∀ (pa' sa' : Nat) (rb' : MachineRegs),
        physAvail - 4 * IO_STEP_PHYS ≤ pa' → slotsAvail - 4 * IO_STEP_SLOTS ≤ sa' →
        rb'.x0 = 2#64 → (m.Heap pa' sa' ∗ rest) ⊢ postRes rb')
    (hsome : ∀ (peerName : List (BitVec 8)) (peerDev : BitVec 8),
      parseCliAddress uuidTryParse (bytesOfString addrStr) = some (peerName, peerDev) →
      ∀ (pa' sa' : Nat) (rb550 : MachineRegs),
        physAvail - 4 * IO_STEP_PHYS ≤ pa' → slotsAvail - 4 * IO_STEP_SLOTS ≤ sa' →
        rb550.sp = rb0.sp - 1248#64 → rb550.x29 = rb0.sp - 96#64 →
        rb550.x19 = cstrBufPtr → rb550.x20 = strBufPtr →
        rb550.x23 = BitVec.ofNat 64 strCap → rb550.x24 = BitVec.ofNat 64 pairs.length →
        MainSimdPreserved rb0 rb550 →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
          (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
            readSavedFrame rb0 ∗
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550
              (if isSend then .send peerName peerDev else .recv peerName peerDev) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
              StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x2f4#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa1 sa1 ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_334 := deps.placement.hrm.no_veneers mainAtom.id 0x334
  have hven_368 := deps.placement.hrm.no_veneers mainAtom.id 0x368
  obtain ⟨_, hspF_al, _, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hsret_bnd32 : ((rb0.sp - 1248#64) + 0x1b8#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x1b8#64 : BitVec 64).toNat = 440 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have haddr_stk : 1200 + m.mallocStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  have hn_le : pairs.length ≤ 2048 := by omega
  have hrbC_eq : rbC = { rbC with
      sp := rb0.sp - 1248#64, x29 := rb0.sp - 96#64,
      x19 := cstrBufPtr, x20 := strBufPtr,
      x21 := BitVec.ofNat 64 pairs.length, x23 := BitVec.ofNat 64 strCap,
      x24 := BitVec.ofNat 64 pairs.length } := by
    cases rbC; dsimp only at hspC h29C h19C h20C h21C h23C h24C
    subst hspC h29C h19C h20C h21C h23C h24C; rfl
  rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn hrbC_eq]; clear hrbC_eq
  obtain ⟨⟨p0, bs0⟩, ⟨p1, bs1⟩, hp⟩ := pairs_eq_of_len2 h2
  have hbs0_eq : bs0 = bytesOfString (if isSend then "send" else "recv") := by
    simpa [hp] using h0_bs
  have hbs1 : bs1 = bytesOfString addrStr := by simpa [hp] using h1_bs
  clear h0_bs h1_bs
  have hbs1_le : bs1.length ≤ 16384 := hbs1 ▸ haddr_len_le
  have hhead := strVec_head_eq m.Block (strCap := strCap) (strBufPtr := strBufPtr)
    (p0 := p0) (bs0 := bs0) (tl := [(p1, bs1)]) (by simp)
  have hslice0 : ctx ⊢
      ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ptsTo p0 .discarded bs0 := by
    simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by omega) hargv_bnd)
  have hslice1 : ctx ⊢
      ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗ ptsTo p1 .discarded bs1 := by
    simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 1) (by omega) hargv_bnd)
  rw [hp, hhead, split_frame_parse (rb0.sp - 1248#64)]
  refine reaches_inspect_regs fun rbInit hrbInit => ?_
  refine Reaches.mono_pre
    (P' := ⌜4 ≤ strCap ∧ [(p0, bs0), (p1, bs1)].length ≤ strCap ∧ strCap ≤ 4096 ∧
        strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧ strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
      ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗
      ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 32 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680 ∗
        readSavedFrame rb0 ∗
        MainCstrBufOwn m.Block cstrBufPtr [(p0, bs0), (p1, bs1)] ∗
        ptsToU64 strBufPtr .full p0 ∗
        ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [(p1, bs1)]) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, bs0), (p1, bs1)].length))
          (16 * (strCap - [(p0, bs0), (p1, bs1)].length)) ∗
        m.Block strBufPtr (16 * strCap) ∗ m.Heap pa1 sa1 ∗
        ptsTo p0 .discarded bs0 ∗ ptsTo p1 .discarded bs1 ∗ rest))
    (by
      conv_lhs => rw [pers_dup ctx, pers_dup ctx]; simp only [Carbon.sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ hslice0) ?_
      refine Entails.trans (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _ hslice1)) ?_
      sep_perm)
    (Reaches.pure_left fun hpure_vec =>
      Reaches.pure_left fun ⟨_, _, hp0_bnd⟩ =>
        Reaches.pure_left fun ⟨_, _, hp1_bnd⟩ => ?_)
  rw [hrbInit]
  have hstr_al8 : strBufPtr.toNat % 8 = 0 := by have := hpure_vec.2.2.2.2.1; omega
  have hsl1_eq : sliceDescsBytes [(p1, bs1)] =
      leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length) := by simp [sliceDescsBytes]
  have had_len_fc : cliAddressAllocLen bs1 ≤ FILE_CAP :=
    Nat.le_trans (cliAddressAllocLen_le bs1) (by dsimp [FILE_CAP]; omega)
  have had_p : optAllocPhysCost (cliAddressAllocLen bs1) ≤ pa1 :=
    Nat.le_trans (optAllocPhysCost_le_io_step had_len_fc) (by omega)
  have had_s : optAllocSlotsCost (cliAddressAllocLen bs1) ≤ sa1 :=
    Nat.le_trans (optAllocSlotsCost_le_io_step _) (by omega)
  let pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen bs1)
  let sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)
  have hpa2_le : physAvail - 4 * IO_STEP_PHYS ≤ pa2 := by
    have := optAllocPhysCost_le_io_step had_len_fc; dsimp [pa2]; omega
  have hsa2_le : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 := by
    have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1); dsimp [sa2]; omega
  cases isSend
  · -- `recv`
    have hbs0 : bs0 = [0x72#8, 0x65#8, 0x63#8, 0x76#8] := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hbs0_eq; rw [hbs0_eq]; decide
    rw [hbs0, hsl1_eq]; unfold ptsToU64
    sym_steps 2; sym_branch hbr_len4; sym_steps 5; sym_branch hbr_send
    sym_steps 4; sym_branch hbr_recv; sym_steps 2
    have hcode_r :
        (ctx ∗ ptsTo p0 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ ptsTo p1 .discarded bs1) ⊢
          CodeAtomLoaded mainAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hctx_r :
        (ctx ∗ ptsTo p0 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ ptsTo p1 .discarded bs1) ⊢
          ctx :=
      sepConj_elim_left _ _
    sym_call (deps.address_ok ((rb0.sp - 1248#64) + 0x1b8#64) p1 .discarded bs1 pa1 sa1)
    have hsimd_ad := mainSimdPreserved_step hsimdC hcs
    rcases had : parseCliAddress uuidTryParse bs1 with _ | ⟨peerName, peerDev⟩
    · dsimp only [CliOptAddressOwn]
      sym_open_inv as ⟨tail24, _, htail24⟩
      unfold ptsToU64
      have h1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h1c0]; sym_steps 2; sym_branch hbr_none
      refine reaches_inspect_regs fun rbE hrbE => ?_
      have hb32 := optAddrNone_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64) vecNoneNicheWord htail24
      rw [h1c0] at hb32
      let postE : SepProp :=
        ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
      refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (postTarget := postE)
        (Entails.trans (Q := postE ∗
            (ptsTo p0 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ ptsTo p1 .discarded bs1))
          (by
            dsimp only [postE, pa2, sa2]; subst hp
            rw [split_frame_parse (rb0.sp - 1248#64), hhead, eq_true hpure_vec, hbs0, hsl1_eq]
            unfold ptsToU64
            simp only [Carbon.pure_true, Carbon.emp_sepConj]; sep_perm)
          (sepConj_elim_left _ _)) ?_
      exact main_free_strvec_exit2 deps hsp0_al hsp0_bnd hn_le
        (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE, h2]; rfl)
        (by rw [hrbE]; exact hsimd_ad)
        (fun pa' rb' hle hx0' =>
          hnone (hbs1 ▸ had) pa' sa2 rb' (Nat.le_trans hpa2_le hle) hsa2_le hx0')
    · dsimp only [CliOptAddressOwn]
      refine Reaches.mono_pre
        (Carbon.sepConj_mono Entails.rfl
          (Carbon.sepConj_mono Entails.rfl
            (Carbon.sepConj_mono Entails.rfl
              (Carbon.sepConj_mono Entails.rfl
                (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _
                  (cliAddressOwn_to_words m.Block ((rb0.sp - 1248#64) + 0x1b8#64) peerName peerDev))))))) ?_
      sym_open_inv as ⟨nameCap, namePtr, devWord, _, hname_c63, hdev_tr⟩
      have ha1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : ((rb0.sp - 1248#64) + 0x1b8#64) + 24#64 = (rb0.sp - 1248#64) + 0x1d0#64 := by
        rw [BitVec.add_assoc]; rfl
      have hp1c0 : ∀ R : SepProp,
          (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 8#64) .full namePtr ∗
            (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 16#64) .full
              (BitVec.ofNat 64 peerName.length) ∗ R)) =
          (ptsTo ((rb0.sp - 1248#64) + 0x1c0#64) .full
            (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 peerName.length)) ∗ R) := by
        intro R
        have ha2 : ((rb0.sp - 1248#64) + 0x1b8#64) + 16#64 = ((rb0.sp - 1248#64) + 0x1c0#64) + 8#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [← Carbon.sepConj_assoc, ha1c0, ha2, ← ptsToU64_pair_eq]
      rw [hp1c0, ha3]; unfold ptsToU64
      sym_steps 2; sym_branch hbr_cmn
      · exfalso
        have hb := beq_iff_eq.mp hbr_cmn
        have htn : (BitVec.ofNat 64 nameCap + 1#64).toNat = 0 := by rw [hb]; rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega
      · sym_steps 7
        refine reaches_inspect_regs fun rb550 hrb550 => ?_
        have hb32 := pair_u64_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64)
          (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 peerName.length) devWord
        rw [ha1c0, ha3] at hb32
        have hstp40 := (ptsToU64_pair_eq ((rb0.sp - 1248#64) + 0x40#64)
          (BitVec.ofNat 64 peerName.length) devWord).symm
        have ha48 : ((rb0.sp - 1248#64) + 0x40#64) + 8#64 = (rb0.sp - 1248#64) + 0x48#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ha48] at hstp40
        have hp550 :
            (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full
                (leBytes64 (BitVec.ofNat 64 peerName.length) ++ leBytes64 devWord) ∗
              ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
              VecHeapOwn m.Block nameCap namePtr peerName) ⊢
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (.recv peerName peerDev) := by
          dsimp only [ParsedCallAt550]; rw [hstp40]; unfold ptsToU64
          refine Entails.trans ?_ (sepExists_intro _ nameCap)
          refine Entails.trans ?_ (sepExists_intro _ namePtr)
          refine Entails.trans ?_ (sepExists_intro _ devWord)
          exact pure_sepConj_intro_left
            ⟨hdev_tr, hname_c63, by rw [hrb550], by rw [hrb550], by rw [hrb550]⟩
            (by sep_perm)
        let post550 : SepProp :=
          ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
            readSavedFrame rb0 ∗
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (.recv peerName peerDev) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
        refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (postTarget := post550)
          (Entails.trans (Q := post550 ∗
              (ptsTo p0 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ ptsTo p1 .discarded bs1))
            (by
              dsimp only [post550, pa2, sa2]; subst hp
              rw [join_frame_60_1056 (rb0.sp - 1248#64), hhead, eq_true hpure_vec, hbs0, hsl1_eq]
              unfold ptsToU64
              simp only [Carbon.pure_true, Carbon.emp_sepConj]
              refine Entails.trans (Q :=
                  (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full
                      (leBytes64 (BitVec.ofNat 64 peerName.length) ++ leBytes64 devWord) ∗
                    ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
                    VecHeapOwn m.Block nameCap namePtr peerName) ∗
                  (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                    ptsToUninit (rb0.sp - 1248#64) 64 ∗
                    ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
                    (ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
                      ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 32 ∗
                      ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680) ∗
                    readSavedFrame rb0 ∗
                    MainCstrBufOwn m.Block cstrBufPtr [(p0, [0x72#8, 0x65#8, 0x63#8, 0x76#8]), (p1, bs1)] ∗
                    (ptsTo strBufPtr .full (leBytes64 p0) ∗
                      ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
                      ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
                      ptsToUninit (strBufPtr + 32#64) (16 * (strCap - 2)) ∗
                      m.Block strBufPtr (16 * strCap)) ∗
                    m.Heap (pa1 - optAllocPhysCost (cliAddressAllocLen bs1))
                      (sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)) ∗
                    rest ∗
                    ptsTo p0 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ ptsTo p1 .discarded bs1))
                (by sep_perm) (Entails.trans (sepConj_mono_left _ hp550) (by sep_perm)))
            (sepConj_elim_left _ _)) ?_
        simpa using hsome peerName peerDev (hbs1 ▸ had) pa2 sa2 rb550 hpa2_le hsa2_le
          (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550])
          (by rw [hrb550]) (by rw [hrb550, h2]; rfl) (by rw [hrb550]; exact hsimd_ad)
  · -- `send`
    have hbs0 : bs0 = [0x73#8, 0x65#8, 0x6e#8, 0x64#8] := by
      simp only [↓reduceIte] at hbs0_eq; rw [hbs0_eq]; decide
    rw [hbs0, hsl1_eq]; unfold ptsToU64
    sym_steps 2; sym_branch hbr_len4; sym_steps 5; sym_branch hbr_send; sym_steps 2
    have hcode_s :
        (ctx ∗ ptsTo p0 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ ptsTo p1 .discarded bs1) ⊢
          CodeAtomLoaded mainAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    have hctx_s :
        (ctx ∗ ptsTo p0 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ ptsTo p1 .discarded bs1) ⊢
          ctx :=
      sepConj_elim_left _ _
    sym_call (deps.address_ok ((rb0.sp - 1248#64) + 0x1b8#64) p1 .discarded bs1 pa1 sa1)
    have hsimd_ad := mainSimdPreserved_step hsimdC hcs
    rcases had : parseCliAddress uuidTryParse bs1 with _ | ⟨peerName, peerDev⟩
    · dsimp only [CliOptAddressOwn]
      sym_open_inv as ⟨tail24, _, htail24⟩
      unfold ptsToU64
      have h1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h1c0]; sym_steps 2; sym_branch hbr_none
      refine reaches_inspect_regs fun rbE hrbE => ?_
      have hb32 := optAddrNone_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64) vecNoneNicheWord htail24
      rw [h1c0] at hb32
      let postE : SepProp :=
        ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 1152 ∗ readSavedFrame rb0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
      refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (postTarget := postE)
        (Entails.trans (Q := postE ∗
            (ptsTo p0 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ ptsTo p1 .discarded bs1))
          (by
            dsimp only [postE, pa2, sa2]; subst hp
            rw [split_frame_parse (rb0.sp - 1248#64), hhead, eq_true hpure_vec, hbs0, hsl1_eq]
            unfold ptsToU64
            simp only [Carbon.pure_true, Carbon.emp_sepConj]; sep_perm)
          (sepConj_elim_left _ _)) ?_
      exact main_free_strvec_exit2 deps hsp0_al hsp0_bnd hn_le
        (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE, h2]; rfl)
        (by rw [hrbE]; exact hsimd_ad)
        (fun pa' rb' hle hx0' =>
          hnone (hbs1 ▸ had) pa' sa2 rb' (Nat.le_trans hpa2_le hle) hsa2_le hx0')
    · dsimp only [CliOptAddressOwn]
      refine Reaches.mono_pre
        (Carbon.sepConj_mono Entails.rfl
          (Carbon.sepConj_mono Entails.rfl
            (Carbon.sepConj_mono Entails.rfl
              (Carbon.sepConj_mono Entails.rfl
                (Carbon.sepConj_mono Entails.rfl (sepConj_mono_left _
                  (cliAddressOwn_to_words m.Block ((rb0.sp - 1248#64) + 0x1b8#64) peerName peerDev))))))) ?_
      sym_open_inv as ⟨nameCap, namePtr, devWord, _, hname_c63, hdev_tr⟩
      have ha1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : ((rb0.sp - 1248#64) + 0x1b8#64) + 24#64 = (rb0.sp - 1248#64) + 0x1d0#64 := by
        rw [BitVec.add_assoc]; rfl
      have hp1c0 : ∀ R : SepProp,
          (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 8#64) .full namePtr ∗
            (ptsToU64 (((rb0.sp - 1248#64) + 0x1b8#64) + 16#64) .full
              (BitVec.ofNat 64 peerName.length) ∗ R)) =
          (ptsTo ((rb0.sp - 1248#64) + 0x1c0#64) .full
            (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 peerName.length)) ∗ R) := by
        intro R
        have ha2 : ((rb0.sp - 1248#64) + 0x1b8#64) + 16#64 = ((rb0.sp - 1248#64) + 0x1c0#64) + 8#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [← Carbon.sepConj_assoc, ha1c0, ha2, ← ptsToU64_pair_eq]
      rw [hp1c0, ha3]; unfold ptsToU64
      sym_steps 2; sym_branch hbr_cmn
      · exfalso
        have hb := beq_iff_eq.mp hbr_cmn
        have htn : (BitVec.ofNat 64 nameCap + 1#64).toNat = 0 := by rw [hb]; rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega
      · sym_steps 8
        refine reaches_inspect_regs fun rb550 hrb550 => ?_
        have hb32 := pair_u64_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64)
          (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 peerName.length) devWord
        rw [ha1c0, ha3] at hb32
        have hstp40 := (ptsToU64_pair_eq ((rb0.sp - 1248#64) + 0x40#64)
          (BitVec.ofNat 64 peerName.length) devWord).symm
        have ha48 : ((rb0.sp - 1248#64) + 0x40#64) + 8#64 = (rb0.sp - 1248#64) + 0x48#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ha48] at hstp40
        have hp550 :
            (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full
                (leBytes64 (BitVec.ofNat 64 peerName.length) ++ leBytes64 devWord) ∗
              ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
              VecHeapOwn m.Block nameCap namePtr peerName) ⊢
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (.send peerName peerDev) := by
          dsimp only [ParsedCallAt550]; rw [hstp40]; unfold ptsToU64
          refine Entails.trans ?_ (sepExists_intro _ nameCap)
          refine Entails.trans ?_ (sepExists_intro _ namePtr)
          refine Entails.trans ?_ (sepExists_intro _ devWord)
          exact pure_sepConj_intro_left
            ⟨hdev_tr, hname_c63, by rw [hrb550], by rw [hrb550], by rw [hrb550]⟩
            (by sep_perm)
        let post550 : SepProp :=
          ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
            readSavedFrame rb0 ∗
            ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (.send peerName peerDev) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest
        refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (postTarget := post550)
          (Entails.trans (Q := post550 ∗
              (ptsTo p0 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ ptsTo p1 .discarded bs1))
            (by
              dsimp only [post550, pa2, sa2]; subst hp
              rw [join_frame_60_1056 (rb0.sp - 1248#64), hhead, eq_true hpure_vec, hbs0, hsl1_eq]
              unfold ptsToU64
              simp only [Carbon.pure_true, Carbon.emp_sepConj]
              refine Entails.trans (Q :=
                  (ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full
                      (leBytes64 (BitVec.ofNat 64 peerName.length) ++ leBytes64 devWord) ∗
                    ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
                    VecHeapOwn m.Block nameCap namePtr peerName) ∗
                  (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
                    ptsToUninit (rb0.sp - 1248#64) 64 ∗
                    ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
                    (ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗
                      ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 32 ∗
                      ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680) ∗
                    readSavedFrame rb0 ∗
                    MainCstrBufOwn m.Block cstrBufPtr [(p0, [0x73#8, 0x65#8, 0x6e#8, 0x64#8]), (p1, bs1)] ∗
                    (ptsTo strBufPtr .full (leBytes64 p0) ∗
                      ptsTo (strBufPtr + 8#64) .full (leBytes64 4#64) ∗
                      ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
                      ptsToUninit (strBufPtr + 32#64) (16 * (strCap - 2)) ∗
                      m.Block strBufPtr (16 * strCap)) ∗
                    m.Heap (pa1 - optAllocPhysCost (cliAddressAllocLen bs1))
                      (sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)) ∗
                    rest ∗
                    ptsTo p0 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ ptsTo p1 .discarded bs1))
                (by sep_perm) (Entails.trans (sepConj_mono_left _ hp550) (by sep_perm)))
            (sepConj_elim_left _ _)) ?_
        simpa using hsome peerName peerDev (hbs1 ▸ had) pa2 sa2 rb550 hpa2_le hsa2_le
          (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550])
          (by rw [hrb550]) (by rw [hrb550, h2]; rfl) (by rw [hrb550]; exact hsimd_ad)

end LibsignalBinary.Proofs.Cli.MainExecParse7
