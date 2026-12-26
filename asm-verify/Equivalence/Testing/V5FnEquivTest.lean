/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Basic

import Equivalence.Proofs.V5FnEquiv
import ProofLib.Arm64.ABI.V2.FnSpecAt
import ProofLib.Arm64.Logic.DslBridge

/-!
# `Equivalence.Testing.V5FnEquivTest`: End-to-End Tests for `Equivalence.Proofs.V5FnEquiv`

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose**: Exercises `Equivalence.Proofs.V5FnEquiv` end-to-end on real static AArch64
  `ET_EXEC` ELF64 binaries parsed by `ElfImage.parse` with genuine `.symtab` / `.strtab` section
  tables and zero dependency on deprecated Shallow V4:
  1. Dual-symbol `FnEquivSyms` with `ArgKind.inScalar` and GPR `ret` (`add_v5_a` vs `add_v5_b`)
     via persistent `FnSpecAt` contracts and `fnEquivSymsFull_of_fnSpecAt_fast`.
  2. Same-symbol `FnEquiv` (`copy_u8`) and dual-symbol `FnEquivSyms` (`copy_u8` vs `copy_u8_rs`)
     with `inBuf 1` + `outBuf 1` via persistent `FnSpecAt` contracts and
     `fnEquiv_of_fnSpecAt_fast` / `fnEquivSyms_of_fnSpecAt_fast`.
-/

set_option autoImplicit false

namespace Equivalence.Testing.V5FnEquivTest

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.ABI.V2 AtomSep.DslBridge Equivalence

/-! ## 1. Minimal Static ELF64 Builder with `.symtab`/`.strtab` -/

@[expose] public def v5CodeBase : BitVec 64 := 0x400000#64
@[expose] public def v5SymEntry : BitVec 64 := 0x400080#64

@[expose] public def le16 (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]

@[expose] public def le32 (n : Nat) : List (BitVec 8) :=
  le16 (n % 65536) ++ le16 (n / 65536)

@[expose] public def le64 (n : Nat) : List (BitVec 8) :=
  le32 (n % 4294967296) ++ le32 (n / 4294967296)

/-- Build a valid compact static AArch64 `ET_EXEC` ELF64 binary with RX `[0x400000, 0x401000)`
    carrying `codeWords` (≤ 4 insns) at `v5SymEntry = 0x400080` and exporting `STT_FUNC` `sym`. -/
@[expose] public def mkV5SymElf (sym : String) (codeWords : List (BitVec 32)) : List (BitVec 8) :=
  let codeBytes := codeWords.flatMap AsmCore.leBytes32
  let rxFileSz := 0x80 + codeBytes.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8] ++ List.replicate 9 0#8 ++
    le16 2 ++ le16 183 ++ le32 1 ++
    le64 v5SymEntry.toNat ++ le64 64 ++ le64 0x90 ++
    le32 0 ++ le16 64 ++ le16 56 ++ le16 1 ++ le16 64 ++ le16 3 ++ le16 0
  let phRx : List (BitVec 8) :=
    le32 1 ++ le32 5 ++
    le64 0 ++ le64 v5CodeBase.toNat ++ le64 v5CodeBase.toNat ++
    le64 rxFileSz ++ le64 rxFileSz ++ le64 0x1000
  let pad1 := List.replicate (0x80 - 64 - 56) 0#8
  let pad2 := List.replicate (0x10 - codeBytes.length) 0#8
  let strtab : List (BitVec 8) := [0#8] ++ bytesOfString sym ++ [0#8]
  let shNull : List (BitVec 8) := List.replicate 64 0#8
  let shSym : List (BitVec 8) :=
    le32 0 ++ le32 2 ++ le64 0 ++ le64 0 ++
    le64 0x150 ++ le64 48 ++ le32 2 ++ le32 1 ++ le64 8 ++ le64 24
  let shStr : List (BitVec 8) :=
    le32 0 ++ le32 3 ++ le64 0 ++ le64 0 ++
    le64 0x180 ++ le64 strtab.length ++ le32 0 ++ le32 0 ++ le64 1 ++ le64 0
  let sym0 : List (BitVec 8) := List.replicate 24 0#8
  let sym1 : List (BitVec 8) :=
    le32 1 ++ [0x12#8, 0#8] ++ le16 1 ++ le64 v5SymEntry.toNat ++ le64 codeBytes.length
  ehdr ++ phRx ++ pad1 ++ codeBytes ++ pad2 ++ shNull ++ shSym ++ shStr ++ sym0 ++ sym1 ++ strtab

/-! ## 2. Instruction Words & Decode Certificates -/

@[expose] public def wAddW0_W0_W1 : BitVec 32 := 0x0b010000#32
@[expose] public def wAddW0_W1_W0 : BitVec 32 := 0x0b000020#32
@[expose] public def wLdrbW2_X0   : BitVec 32 := 0x39400002#32
@[expose] public def wStrbW2_X1   : BitVec 32 := 0x39000022#32
@[expose] public def wLdrbW3_X0   : BitVec 32 := 0x39400003#32
@[expose] public def wStrbW3_X1   : BitVec 32 := 0x39000023#32
@[expose] public def wRet         : BitVec 32 := 0xd65f03c0#32

private theorem dec_addW0_W0_W1 :
    Arm64.decode wAddW0_W0_W1 =
      some (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by decide

private theorem dec_addW0_W1_W0 :
    Arm64.decode wAddW0_W1_W0 =
      some (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) := by decide

private theorem dec_ldrbW2_X0 :
    Arm64.decode wLdrbW2_X0 =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) := by decide

private theorem dec_strbW2_X1 :
    Arm64.decode wStrbW2_X1 =
      some (.str .B8 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)) := by decide

private theorem dec_ldrbW3_X0 :
    Arm64.decode wLdrbW3_X0 =
      some (.ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)) := by decide

private theorem dec_strbW3_X1 :
    Arm64.decode wStrbW3_X1 =
      some (.str .B8 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)) := by decide

private theorem dec_ret :
    Arm64.decode wRet = some (.ret (.gpr 30#5)) := by decide

/-! ## 3. Compact ELF Carve Helper (`memPool m (elfFrozenDom img) ⊢ |==> codeAt ...`) -/

private def elfSymCodeOk (elfBytes : List (BitVec 8)) (sym : String)
    (words : List (BitVec 32)) : Bool :=
  match ElfImage.parse elfBytes with
  | .error _ => false
  | .ok img =>
      let codeBytes := words.flatMap AsmCore.leBytes32
      decide (findSymbolAddr? img sym = some v5SymEntry) &&
      decide ((img.segments.filter fun r => r.perm == Perm.rw) = []) &&
      match img.segments with
      | [reg] =>
          decide (reg.perm = Perm.rx) &&
          decide (reg.start = v5CodeBase) &&
          decide (0x80 + codeBytes.length ≤ reg.bytes.length) &&
          decide (codeBytes.length < 2 ^ 32) &&
          (List.range codeBytes.length).all fun i =>
            decide (reg.bytes[0x80 + i]? = codeBytes[i]?)
      | _ => false

private structure ElfSymParsed (elfBytes : List (BitVec 8)) (sym : String)
    (words : List (BitVec 32)) (img : ElfImage) : Prop where
  hParse  : ElfImage.parse elfBytes = .ok img
  hSym    : findSymbolAddr? img sym = some v5SymEntry
  hNoRw   : (img.segments.filter fun r => r.perm == Perm.rw) = []
  hBytes  : ∀ (m : Memory), ElfCodeLoaded img m →
    ∀ (k : Nat) (hk : k < (words.flatMap AsmCore.leBytes32).length),
      m.perm (v5SymEntry + BitVec.ofNat 64 k) = some Perm.rx ∧
      m.isLazyFree (v5SymEntry + BitVec.ofNat 64 k) = false ∧
      m.read8 (v5SymEntry + BitVec.ofNat 64 k) = (words.flatMap AsmCore.leBytes32)[k]'hk ∧
      elfFrozenDom img (v5SymEntry + BitVec.ofNat 64 k) = true

private theorem elfSymParsed_of_ok {elfBytes : List (BitVec 8)} {sym : String}
    {words : List (BitVec 32)} (h : elfSymCodeOk elfBytes sym words = true) :
    ∃ img, ElfSymParsed elfBytes sym words img := by
  unfold elfSymCodeOk at h
  cases hP : ElfImage.parse elfBytes with
  | error _ => rw [hP] at h; cases h
  | ok img =>
    rw [hP] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hSym, hNoRw⟩, hSeg⟩
    cases hS : img.segments with
    | nil => simp [hS] at hSeg
    | cons reg rest =>
      cases rest with
      | cons _ _ => simp [hS] at hSeg
      | nil =>
        simp only [hS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hSeg
        rcases hSeg with ⟨⟨⟨⟨hPerm, hStart⟩, hLen⟩, hSmall⟩, hAll⟩
        refine ⟨img, { hParse := hP, hSym := hSym, hNoRw := hNoRw, hBytes := ?_ }⟩
        intro m hCode k hk
        have hregMem : reg ∈ img.segments := by rw [hS]; exact List.mem_cons_self
        have hAt := hCode reg hregMem (Or.inl hPerm) (0x80 + k) (by omega)
        have hAddr : reg.start + BitVec.ofNat 64 (0x80 + k) = v5SymEntry + BitVec.ofNat 64 k := by
          rw [hStart, BitVec.ofNat_add, ← BitVec.add_assoc]
          rfl
        rw [hAddr] at hAt
        have hByteEq : reg.bytes[0x80 + k]'(by omega) = (words.flatMap AsmCore.leBytes32)[k]'hk := by
          have hb := hAll k hk
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk] at hb
          exact Option.some.inj hb
        have hFroz : elfFrozenDom img (v5SymEntry + BitVec.ofNat 64 k) = true := by
          unfold elfFrozenDom
          rw [hS]
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨by rw [hPerm]; rfl, ?_⟩
          rw [hStart]
          have hSum : (v5SymEntry + BitVec.ofNat 64 k).toNat = 0x400080 + k := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hE : v5SymEntry.toNat = 0x400080 := rfl
            rw [hE, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hB : v5CodeBase.toNat = 0x400000 := rfl
          rw [hSum, hB]; omega
        exact ⟨hAt.1.trans (congrArg some hPerm), hAt.2.1, hAt.2.2.trans hByteEq, hFroz⟩

private theorem leBytes32_len (w : BitVec 32) : (AsmCore.leBytes32 w).length = 4 := rfl

private theorem flatMap_leBytes32_len (ws : List (BitVec 32)) :
    (ws.flatMap AsmCore.leBytes32).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, leBytes32_len, ih]
    omega

private theorem flatMap_leBytes32_getElem (ws : List (BitVec 32)) (idx j : Nat)
    (hIdx : idx < ws.length) (hj : j < 4) :
    (ws.flatMap AsmCore.leBytes32)[4 * idx + j]'(by rw [flatMap_leBytes32_len]; omega) =
      (AsmCore.leBytes32 (ws[idx]'hIdx))[j]'(by rw [leBytes32_len]; exact hj) := by
  induction ws generalizing idx with
  | nil => simp at hIdx
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [leBytes32_len]; exact hj)
    | succ idx' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (AsmCore.leBytes32 hd).length ≤ 4 * (idx' + 1) + j := by
        rw [leBytes32_len]; omega
      rw [List.getElem_append_right hge]
      have hSub : 4 * (idx' + 1) + j - (AsmCore.leBytes32 hd).length = 4 * idx' + j := by
        rw [leBytes32_len]; omega
      simpa only [hSub] using ih idx' (by simpa using hIdx)

private theorem carve_word_from_frozen {img : ElfImage} {m : Memory}
    {words : List (BitVec 32)} {sym : String} {elfBytes : List (BitVec 8)}
    (P : ElfSymParsed elfBytes sym words img) (hCode : ElfCodeLoaded img m)
    {idx : Nat} {w : BitVec 32} (hw : words[idx]? = some w) :
    memPool m (elfFrozenDom img) ⊢ codeAt (v5SymEntry + BitVec.ofNat 64 (4 * idx)) (leBytes32 w) := by
  have hIdx : idx < words.length := (List.getElem?_eq_some_iff.mp hw).1
  have hEqW : words[idx]'hIdx = w := (List.getElem?_eq_some_iff.mp hw).2
  have hLen : 4 * idx + 4 ≤ (words.flatMap AsmCore.leBytes32).length := by
    rw [flatMap_leBytes32_len]; omega
  let base := v5SymEntry + BitVec.ofNat 64 (4 * idx)
  have hSub : ∀ a, addrRangeDom base (leBytes32 w).length a = true → elfFrozenDom img a = true := by
    intro a ha
    simp only [addrRangeDom, decide_eq_true_eq] at ha
    have hle4 : (leBytes32 w).length = 4 := rfl
    have hk : 4 * idx + (a - base).toNat < (words.flatMap AsmCore.leBytes32).length := by omega
    have hAeq : a = v5SymEntry + BitVec.ofNat 64 (4 * idx + (a - base).toNat) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      change a = base + (a - base)
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rw [hAeq]
    exact (P.hBytes m hCode _ hk).2.2.2
  rw [memPool_carve m hSub]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  rw [memPool_range_rx m base (leBytes32 w) (by rw [leBytes32_len]; decide)]
  · exact sepConj_elim_left _ _
  · intro i hi
    have h4 : (leBytes32 w).length = 4 := rfl
    have hk : 4 * idx + i < (words.flatMap AsmCore.leBytes32).length := by omega
    have hAeq : base + BitVec.ofNat 64 i = v5SymEntry + BitVec.ofNat 64 (4 * idx + i) := by
      dsimp only [base]; rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [hAeq]
    obtain ⟨hp, hl, hr, _⟩ := P.hBytes m hCode (4 * idx + i) hk
    refine ⟨hp, hl, hr.trans ?_⟩
    have hget := flatMap_leBytes32_getElem words idx i hIdx (by omega)
    simpa only [hEqW] using hget

private theorem leBytes32_pack_v5 (w : BitVec 32) :
    (leBytes32 w)[3]'(by rw [leBytes32_len]; decide) ++
    (leBytes32 w)[2]'(by rw [leBytes32_len]; decide) ++
    (leBytes32 w)[1]'(by rw [leBytes32_len]; decide) ++
    (leBytes32 w)[0]'(by rw [leBytes32_len]; decide) = w := by
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [*]
  · split
    · simp [*, show 8 + (i - 8) = i by omega]
    · split
      · simp [*, show 16 + (i - 8 - 8) = i by omega]
      · simp [show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem fetchMem_of_codeWord {m : Memory} {pc : BitVec 64} {w : BitVec 32} {inst : Instr}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode w = some inst)
    (hcode : ∀ (i : Nat) (hi : i < (leBytes32 w).length),
      m.perm (pc + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (pc + BitVec.ofNat 64 i) = false ∧
      m.read8 (pc + BitVec.ofNat 64 i) = (leBytes32 w)[i]'hi) :
    Program.pureMem.fetchMem m pc = some inst := by
  have hb0 := hcode 0 (by rw [leBytes32_len]; decide)
  have hb1 := hcode 1 (by rw [leBytes32_len]; decide)
  have hb2 := hcode 2 (by rw [leBytes32_len]; decide)
  have hb3 := hcode 3 (by rw [leBytes32_len]; decide)
  have ha0 : pc + BitVec.ofNat 64 0 = pc := BitVec.add_zero pc
  have ha1 : pc + BitVec.ofNat 64 1 = pc + 1#64 := rfl
  have ha2 : pc + BitVec.ofNat 64 2 = pc + 2#64 := rfl
  have ha3 : pc + BitVec.ofNat 64 3 = pc + 3#64 := rfl
  have ha11 : pc + 1#64 + 1#64 = pc + 2#64 := by
    rw [BitVec.add_assoc]; exact congrArg (pc + ·) (by decide)
  have ha21 : pc + 2#64 + 1#64 = pc + 3#64 := by
    rw [BitVec.add_assoc]; exact congrArg (pc + ·) (by decide)
  rw [ha0] at hb0; rw [ha1] at hb1; rw [ha2] at hb2; rw [ha3] at hb3
  have hce : m.canExec pc 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha11, ha21, hb0.1, hb1.1, hb2.1, hb3.1]; rfl
  have hr : m.read32 pc = w := by
    simp only [Mem.read32, BitVec.add_zero, hb0.2.2, hb1.2.2, hb2.2.2, hb3.2.2]
    exact leBytes32_pack_v5 w
  unfold CpuProgram.fetchMem
  simp only [halign, ne_eq, not_true_eq_false, ↓reduceIte, hce, Bool.not_true,
    Bool.false_eq_true, hr, hdec]

private theorem allIcacheSynced_4_of_icache {s : State} {pc : BitVec 64}
    (hic : ∀ i : Nat, i < 4 → s.icache (pc + BitVec.ofNat 64 i) = .synced) :
    s.allIcacheSynced pc 4 = true := by
  have h0 : s.icache pc = .synced := by simpa using hic 0 (by omega)
  have h1 : s.icache (pc + 1#64) = .synced := by simpa using hic 1 (by omega)
  have h2 : s.icache (pc + 1#64 + 1#64) = .synced := by
    have ha : pc + 1#64 + 1#64 = pc + BitVec.ofNat 64 2 := by bv_omega
    rw [ha]; exact hic 2 (by omega)
  have h3 : s.icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
    have ha : pc + 1#64 + 1#64 + 1#64 = pc + BitVec.ofNat 64 3 := by bv_omega
    rw [ha]; exact hic 3 (by omega)
  simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl

private theorem fetchState_of_fetchMem {s : State} {inst : Instr}
    (hf : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hic : ∀ i : Nat, i < 4 → s.icache (s.pc + BitVec.ofNat 64 i) = .synced) :
    Program.pureMem.fetchState s = some inst := by
  simp only [CpuProgram.fetchState, allIcacheSynced_4_of_icache hic,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf]

private theorem stepReaches_of_pure_inst {done : State → Prop} {s : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (hnext : StepReaches Program.pureMem done (execInstPure inst s)) :
    StepReaches Program.pureMem done s :=
  StepReaches.step hrun ⟨execInstPure inst s, Step.exec hrun hfetch hnotSvc⟩ fun s' hs => by
    cases hs with
    | exec _ hF _ => rw [hfetch] at hF; injection hF with hi; subst hi; exact hnext
    | exec_svc _ hF _ => rw [hfetch] at hF; injection hF with hi; exact absurd hi hnotSvc
    | halt_unmapped _ hF => rw [hfetch] at hF; cases hF

/-! ## 4. Test 1: Dual-Symbol `inScalar` + GPR `ret` via `fnEquivSymsFull_of_fnSpecAt_fast` -/

@[expose] public def v5AddElfA : List (BitVec 8) := mkV5SymElf "add_v5_a" [wAddW0_W0_W1, wRet]
@[expose] public def v5AddElfB : List (BitVec 8) := mkV5SymElf "add_v5_b" [wAddW0_W1_W0, wRet]

@[expose] public def v5AddIO : FnIO where
  args := [(.gpr 0#5, .inScalar 32), (.gpr 1#5, .inScalar 32)]
  ret  := [(.gpr 0#5, 32)]

private theorem addOkA : elfSymCodeOk v5AddElfA "add_v5_a" [wAddW0_W0_W1, wRet] = true := by decide +kernel
private theorem addOkB : elfSymCodeOk v5AddElfB "add_v5_b" [wAddW0_W1_W0, wRet] = true := by decide +kernel
private theorem addFastA : fastCheckRxNoSvcNoMsrTpidr v5AddElfA = true := by decide +kernel
private theorem addFastB : fastCheckRxNoSvcNoMsrTpidr v5AddElfB = true := by decide +kernel

/-- Shared `CallSpec` for 32-bit addition `w0 := w0 + w1` (V2/V5 `CallSig.c 2 1 0 .sysv`). -/
private def addU32CallSpec : CallSpec where
  sig  := CallSig.c 2 1 0 .sysv
  pre  := fun _ => emp
  post := fun args rets =>
    ⌜(CallSpec.a64 rets 0).setWidth 32 =
      (CallSpec.a64 args 0).setWidth 32 + (CallSpec.a64 args 1).setWidth 32⌝

private theorem exec_add32_lsl0 (s : State) (rd rn rm : Reg) :
    execInstPure (.addSubShift .W32 .ADD rd rn rm .LSL 0) s =
      (s.writeReg64 rd (((s.readReg64 rn).setWidth 32 + (s.readReg64 rm).setWidth 32).zeroExtend 64)).advancePC := by
  simp only [execInstPure, execAddSubShift, shiftVal, shift32, evalAddSub, AddWithCarry32,
    CpuState.readReg, CpuState.readReg32, CpuState.writeReg, BitVec.truncate, BitVec.zeroExtend,
    Nat.zero_mod, BitVec.shiftLeft_zero, ↓reduceIte, Bool.false_eq_true]
  congr 2; bv_omega

private theorem addU32_fnSpecAt (wAdd : BitVec 32) (rn rm : Reg)
    (hdec : Arm64.decode wAdd = some (.addSubShift .W32 .ADD (.gpr 0#5) rn rm .LSL 0))
    (hrn : rn = .gpr 0#5 ∨ rn = .gpr 1#5) (hrm : rm = .gpr 0#5 ∨ rm = .gpr 1#5)
    (hcomm : ∀ rb : MachineRegs,
      (rb.readReg64 rn).setWidth 32 + (rb.readReg64 rm).setWidth 32 =
      rb.x0.setWidth 32 + rb.x1.setWidth 32) :
    (codeAt v5SymEntry (leBytes32 wAdd) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wRet)) ⊢
      FnSpecAt (fun _ => False) v5SymEntry addU32CallSpec := by
  refine fnSpecAt_of_abiCallOk ?_
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [CallSpec.toAbiSpec, addU32CallSpec, CallSig.c, CallSig.readArgs, CallSig.readRets,
    RegLoc.gprs, List.finRange, List.take, List.map, RegLoc.read, readGpr8, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64]
  rw [stackBelow_zero, sepConj_emp, sepConj_emp]
  let codes : List (BitVec 64 × List (BitVec 8)) :=
    [(v5SymEntry, leBytes32 wAdd), (v5SymEntry + 4#64, leBytes32 wRet)]
  have hpre :
      ((codeAt v5SymEntry (leBytes32 wAdd) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wRet)) ∗ regsOwn rb) =
      (codeRangesSep codes ∗ roRangesSep [] ∗ regsOwn rb ∗ rwRangesSep []) := by
    dsimp only [codes]
    simp only [codeRangesSep_cons, codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil,
      sepConj_emp, emp_sepConj]
  rw [hpre]
  refine Reaches.of_pure_stepReaches
    (done := fun s' => s'.pc = rb.x30 ∧
      (MachineRegs.ofState s').x0.setWidth 32 = rb.x0.setWidth 32 + rb.x1.setWidth 32 ∧
      CalleeSavedPreservedFor .sysv rb (MachineRegs.ofState s')) ?_ ?_
  · intro s hrun hpc hrb _ _ hcodes hic _ _
    have hc0 := hcodes (v5SymEntry, leBytes32 wAdd) (by simp [codes])
    have hc1 := hcodes (v5SymEntry + 4#64, leBytes32 wRet) (by simp [codes])
    have hic0 := hic (v5SymEntry, leBytes32 wAdd) (by simp [codes])
    have hic1 := hic (v5SymEntry + 4#64, leBytes32 wRet) (by simp [codes])
    have hf0 : Program.pureMem.fetchState s =
        some (.addSubShift .W32 .ADD (.gpr 0#5) rn rm .LSL 0) :=
      fetchState_of_fetchMem (by rw [hpc]; exact fetchMem_of_codeWord (by decide) hdec hc0)
        (by rw [hpc]; exact fun i hi => hic0 i hi)
    refine stepReaches_of_pure_inst hrun hf0 (fun h => by cases h) ?_
    rw [exec_add32_lsl0]
    let sum32 : BitVec 32 := (s.readReg64 rn).setWidth 32 + (s.readReg64 rm).setWidth 32
    let s1 : State := (s.writeReg64 (.gpr 0#5) (sum32.zeroExtend 64)).advancePC
    have hs1_pc : s1.pc = v5SymEntry + 4#64 := by
      dsimp only [s1, CpuState.advancePC]; exact congrArg (· + 4#64) hpc
    have hf1 : Program.pureMem.fetchState s1 = some (.ret (.gpr 30#5)) :=
      fetchState_of_fetchMem (by rw [hs1_pc]; exact fetchMem_of_codeWord (by decide) dec_ret hc1)
        (by rw [hs1_pc]; exact fun i hi => hic1 i hi)
    refine stepReaches_of_pure_inst hrun hf1 (fun h => by cases h) ?_
    refine StepReaches.here ⟨⟨?_, ?_, ?_⟩, hrun, rfl, rfl, rfl, rfl,
      fun _ ha => by simp [inByteRanges] at ha, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun _ => Nat.le_refl _⟩
    · rw [← hrb]; rfl
    · have hsum : sum32 = rb.x0.setWidth 32 + rb.x1.setWidth 32 := by
        dsimp only [sum32]; rw [← hrb]
        have hr1 : (MachineRegs.ofState s).readReg64 rn = s.readReg64 rn := by
          rcases hrn with rfl | rfl <;> rfl
        have hr2 : (MachineRegs.ofState s).readReg64 rm = s.readReg64 rm := by
          rcases hrm with rfl | rfl <;> rfl
        rw [← hr1, ← hr2]; exact hcomm (MachineRegs.ofState s)
      change (sum32.zeroExtend 64).setWidth 32 = _
      rw [← hsum]; bv_omega
    · rw [← hrb]
      simp only [CalleeSavedPreservedFor, MachineRegs.ofState, CpuState.advancePC,
        CpuState.writeReg64]
      constructor <;> rfl
  · intro s' ⟨hpc', hx0', hpres⟩
    simp only [List.map_nil, roRangesSep_nil, rwRangesSep_nil, emp_sepConj, sepConj_emp]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (pure_sepConj_intro_left hpc' Entails.rfl) ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
    refine Entails.trans (pure_sepConj_intro_left hpres Entails.rfl) ?_
    refine sepConj_mono Entails.rfl ?_
    exact pure_sepConj_intro_right hx0' Entails.rfl

private def addModelR (inp : FnInputs) (_r : Reg) (w : Nat) : BitVec w :=
  match inp.scalars with
  | [⟨32, a⟩, ⟨32, b⟩] => (a + b).setWidth w
  | _ => 0#w

private theorem add_side_spec {elfBytes : List (BitVec 8)} {sym : String} {wAdd : BitVec 32}
    {rn rm : Reg} {img : ElfImage}
    (P : ElfSymParsed elfBytes sym [wAdd, wRet] img)
    (hdec : Arm64.decode wAdd = some (.addSubShift .W32 .ADD (.gpr 0#5) rn rm .LSL 0))
    (hrn : rn = .gpr 0#5 ∨ rn = .gpr 1#5) (hrm : rm = .gpr 0#5 ∨ rm = .gpr 1#5)
    (hcomm : ∀ rb : MachineRegs,
      (rb.readReg64 rn).setWidth 32 + (rb.readReg64 rm).setWidth 32 =
      rb.x0.setWidth 32 + rb.x1.setWidth 32) :
    ∀ s0 : State, FnEntry img v5SymEntry v5AddIO 0 s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧ spec.sig.stackNeed ≤ 0 ∧
        ((codeAt v5SymEntry (leBytes32 wAdd) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wRet)) ⊢
          FnSpecAt (fun _ => False) v5SymEntry spec) ∧
        (∀ rb', AtomSep.SepNoStop (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep v5AddIO s0 ∗ writableSep img ⊢ |==> spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr → sf.status = .Running → CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ v5AddIO.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = ([] : List (BitVec 8))) ∧
          (∀ r k, (r, k) ∈ v5AddIO.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ v5AddIO.ret → (sf.readReg64 r).setWidth w = addModelR (fnInputs v5AddIO s0) r w) ∧
          (∀ v w, (v, w) ∈ v5AddIO.fRet → (sf.vregs.read v).setWidth w = 0#w)) :=
  fun s0 _ => ⟨addU32CallSpec, rfl, Nat.le_refl _,
    addU32_fnSpecAt wAdd rn rm hdec hrn hrm hcomm,
    fun _ => by dsimp only [addU32CallSpec]; infer_instance,
    by dsimp only [addU32CallSpec]; exact Entails.trans (sepConj_elim_right _ _) (by
        unfold writableSep; rw [P.hNoRw]; exact bupd_intro _),
    fun sf _ _ _ _ hhold => by
      have hx0 : (sf.readReg64 (.gpr 0#5)).setWidth 32 =
          (s0.readReg64 (.gpr 0#5)).setWidth 32 + (s0.readReg64 (.gpr 1#5)).setWidth 32 :=
        GroundHoldsAt.pure_elim hhold
      refine ⟨fun r k hm hk => (by simp [v5AddIO] at hm; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hk),
        fun r k hm hk => (by simp [v5AddIO] at hm; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hk),
        fun r w hm => by
          simp only [v5AddIO, List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          simpa [addModelR, fnInputs, inScalars, v5AddIO] using hx0,
        fun _ _ hm => by simp [v5AddIO] at hm⟩⟩

/-- Test 1: Dual-symbol `FnEquivSyms` with `inScalar` + GPR `ret` proved in one call via
    `fnEquivSymsFull_of_fnSpecAt_fast` from persistent `FnSpecAt` contracts. -/
public theorem test_v5_fnEquivSyms_addScalar :
    FnEquivSyms v5AddElfA v5AddElfB "add_v5_a" "add_v5_b" v5AddIO 0 0 := by
  obtain ⟨_, PA⟩ := elfSymParsed_of_ok addOkA
  obtain ⟨_, PB⟩ := elfSymParsed_of_ok addOkB
  exact fnEquivSymsFull_of_fnSpecAt_fast
    (fun _ _ _ => []) (R := addModelR) (FR := fun _ _ w => 0#w)
    PA.hParse PA.hSym addFastA
    (fun m hm => Entails.trans
      (memPool_elfFrozenDom_sep hm (carve_word_from_frozen PA hm (idx := 0) rfl)
        (carve_word_from_frozen PA hm (idx := 1) rfl))
      (bupd_intro _))
    (add_side_spec PA dec_addW0_W0_W1 (Or.inl rfl) (Or.inr rfl) (fun _ => rfl))
    PB.hParse PB.hSym addFastB
    (fun m hm => Entails.trans
      (memPool_elfFrozenDom_sep hm (carve_word_from_frozen PB hm (idx := 0) rfl)
        (carve_word_from_frozen PB hm (idx := 1) rfl))
      (bupd_intro _))
    (add_side_spec PB dec_addW0_W1_W0 (Or.inr rfl) (Or.inl rfl) (fun _ => BitVec.add_comm _ _))

/-! ## 5. Tests 2 & 3: Buffer-Indexed `FnEquiv` & `FnEquivSyms` (`inBuf 1` + `outBuf 1`) -/

@[expose] public def v5CopyElfA : List (BitVec 8) :=
  mkV5SymElf "copy_u8" [wLdrbW2_X0, wStrbW2_X1, wRet]

@[expose] public def v5CopyElfB : List (BitVec 8) :=
  mkV5SymElf "copy_u8" [wLdrbW3_X0, wStrbW3_X1, wRet]

@[expose] public def v5CopyElfB_rs : List (BitVec 8) :=
  mkV5SymElf "copy_u8_rs" [wLdrbW3_X0, wStrbW3_X1, wRet]

@[expose] public def v5CopyIO : FnIO where
  args := [(.gpr 0#5, .inBuf 1), (.gpr 1#5, .outBuf 1)]
  ret  := []

private theorem copyOkA : elfSymCodeOk v5CopyElfA "copy_u8" [wLdrbW2_X0, wStrbW2_X1, wRet] = true := by decide +kernel
private theorem copyOkB : elfSymCodeOk v5CopyElfB "copy_u8" [wLdrbW3_X0, wStrbW3_X1, wRet] = true := by decide +kernel
private theorem copyOkB_rs : elfSymCodeOk v5CopyElfB_rs "copy_u8_rs" [wLdrbW3_X0, wStrbW3_X1, wRet] = true := by decide +kernel
private theorem copyFastA : fastCheckRxNoSvcNoMsrTpidr v5CopyElfA = true := by decide +kernel
private theorem copyFastB : fastCheckRxNoSvcNoMsrTpidr v5CopyElfB = true := by decide +kernel
private theorem copyFastB_rs : fastCheckRxNoSvcNoMsrTpidr v5CopyElfB_rs = true := by decide +kernel

/-- Shared `CallSpec` for 1-byte buffer copy `*x1 := *x0` (V2/V5 `CallSig.c 2 0 0 .sysv`). -/
private def copyU8CallSpec (bIn bOut : BitVec 8) : CallSpec where
  sig  := CallSig.c 2 0 0 .sysv
  pre  := fun args =>
    ptsTo (CallSpec.a64 args 0) .full [bIn] ∗ ptsTo (CallSpec.a64 args 1) .full [bOut]
  post := fun args _ =>
    ptsTo (CallSpec.a64 args 0) .full [bIn] ∗ ptsTo (CallSpec.a64 args 1) .full [bIn]

private theorem copyU8_fnSpecAt (wLdr wStr : BitVec 32) (rt : BitVec 5)
    (hdecL : Arm64.decode wLdr = some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)))
    (hdecS : Arm64.decode wStr = some (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)))
    (hrt : rt = 2#5 ∨ rt = 3#5) (bIn bOut : BitVec 8) :
    (codeAt v5SymEntry (leBytes32 wLdr) ∗
     codeAt (v5SymEntry + 4#64) (leBytes32 wStr) ∗
     codeAt (v5SymEntry + 8#64) (leBytes32 wRet)) ⊢
      FnSpecAt (fun _ => False) v5SymEntry (copyU8CallSpec bIn bOut) := by
  refine fnSpecAt_of_abiCallOk ?_
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [CallSpec.toAbiSpec, copyU8CallSpec]
  have ha0 : CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 0 = rb.x0 := rfl
  have ha1 : CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 1 = rb.x1 := rfl
  rw [ha0, ha1]
  dsimp only [CallSig.c]
  rw [stackBelow_zero, emp_sepConj]
  let codes : List (BitVec 64 × List (BitVec 8)) :=
    [(v5SymEntry, leBytes32 wLdr), (v5SymEntry + 4#64, leBytes32 wStr),
     (v5SymEntry + 8#64, leBytes32 wRet)]
  let rws : List (BitVec 64 × List (BitVec 8)) := [(rb.x0, [bIn]), (rb.x1, [bOut])]
  have hpre :
      ((codeAt v5SymEntry (leBytes32 wLdr) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wStr) ∗
        codeAt (v5SymEntry + 8#64) (leBytes32 wRet)) ∗
       regsOwn rb ∗ (ptsTo rb.x0 .full [bIn] ∗ ptsTo rb.x1 .full [bOut])) =
      (codeRangesSep codes ∗ roRangesSep [] ∗ regsOwn rb ∗ rwRangesSep rws) := by
    dsimp only [codes, rws]
    simp only [codeRangesSep_cons, codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons,
      rwRangesSep_nil, sepConj_emp, emp_sepConj, sepConj_assoc]
  rw [hpre]
  -- Extract disjointness of `rb.x0` and `rb.x1` from `ptsTo rb.x0 .full [bIn] ∗ ptsTo rb.x1 .full [bOut]`:
  have hDisj : rb.x0 ≠ rb.x1 →
      Reaches (fun _ => False) v5SymEntry
        (codeRangesSep codes ∗ roRangesSep [] ∗ regsOwn rb ∗ rwRangesSep rws)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ emp ∗
            (ptsTo rb.x0 .full [bIn] ∗ ptsTo rb.x1 .full [bIn])) := by
    intro hne
    refine Reaches.of_pure_stepReaches
      (done := fun s' => s'.pc = rb.x30 ∧
        s'.mem.readBytes rb.x0 1 = [bIn] ∧
        s'.mem.readBytes rb.x1 1 = [bIn] ∧
        CalleeSavedPreservedFor .sysv rb (MachineRegs.ofState s')) ?_ ?_
    · intro s hrun hpc hrb hva _ hcodes hic _ hrws
      have hc0 := hcodes (v5SymEntry, leBytes32 wLdr) (by simp [codes])
      have hc1 := hcodes (v5SymEntry + 4#64, leBytes32 wStr) (by simp [codes])
      have hc2 := hcodes (v5SymEntry + 8#64, leBytes32 wRet) (by simp [codes])
      have hic0 := hic (v5SymEntry, leBytes32 wLdr) (by simp [codes])
      have hic1 := hic (v5SymEntry + 4#64, leBytes32 wStr) (by simp [codes])
      have hic2 := hic (v5SymEntry + 8#64, leBytes32 wRet) (by simp [codes])
      have hrw0 := hrws (rb.x0, [bIn]) (by simp [rws]) 0 (by simp)
      have hrw1 := hrws (rb.x1, [bOut]) (by simp [rws]) 0 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_zero] at hrw0 hrw1
      have hx0 : s.readReg64 (.gpr 0#5) = rb.x0 := by rw [← hrb]; rfl
      have hx1 : s.readReg64 (.gpr 1#5) = rb.x1 := by rw [← hrb]; rfl
      have hf0 : Program.pureMem.fetchState s =
          some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)) :=
        fetchState_of_fetchMem (by rw [hpc]; exact fetchMem_of_codeWord (by decide) hdecL hc0)
          (by rw [hpc]; exact fun i hi => hic0 i hi)
      refine stepReaches_of_pure_inst hrun hf0 (fun h => by cases h) ?_
      have hcr0 : s.mem.canRead rb.x0 1 = true := by
        have hmr : s.mem.metaReadable rb.x0 = true := by
          unfold Mem.metaReadable
          have hl0 := hrw0.2.1
          unfold Mem.isLazyFree at hl0
          cases hc : s.mem.cells rb.x0 with
          | none => rfl
          | some cell =>
            rcases cell with ⟨mp, _⟩
            cases mp with
            | none => rfl
            | some pm =>
              rw [hc] at hl0; dsimp only at hl0 ⊢
              change !pm.2.lazyFree = true; rw [hl0]; rfl
        simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, hrw0.1, hmr]; rfl
      have hut_of_lt : ∀ (st : State) (a : BitVec 64), a.toNat < 2 ^ 48 → st.untagDataAddr a = a := by
        intro st a hlt
        unfold CpuState.untagDataAddr
        cases st.tbi0
        · rfl
        · have hmask : a &&& 0x00ffffffffffffff#64 = a := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and]
            have hlt56 : a.toNat < 2 ^ 56 := Nat.lt_of_lt_of_le hlt (by decide)
            have hland : a.toNat &&& (2 ^ 56 - 1) = a.toNat := by
              rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]
            simpa using hland
          simp [hmask]
      have hut0 : s.untagDataAddr rb.x0 = rb.x0 :=
        hut_of_lt s rb.x0 (hva rb.x0 (by simp [hrw0.1, Option.mapped]))
      have hs1_eq : execInstPure (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)) s =
          (s.writeReg64 (.gpr rt) (bIn.zeroExtend 64)).advancePC := by
        simp only [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          evalAddrMode, Mem.readSized, hx0, BitVec.add_zero, hut0, hcr0,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.writeReg,
          BitVec.zeroExtend, BitVec.truncate]
        rw [hrw0.2.2]; congr 2; bv_omega
      rw [hs1_eq]
      let s1 : State := (s.writeReg64 (.gpr rt) (bIn.zeroExtend 64)).advancePC
      have hs1_pc : s1.pc = v5SymEntry + 4#64 := by
        dsimp only [s1, CpuState.advancePC]; exact congrArg (· + 4#64) hpc
      have hf1 : Program.pureMem.fetchState s1 =
          some (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)) :=
        fetchState_of_fetchMem (by rw [hs1_pc]; exact fetchMem_of_codeWord (by decide) hdecS hc1)
          (by rw [hs1_pc]; exact fun i hi => hic1 i hi)
      refine stepReaches_of_pure_inst hrun hf1 (fun h => by cases h) ?_
      have hcw1 : s1.mem.canWrite rb.x1 1 = true := by
        simp only [s1, CpuState.advancePC, CpuState.writeReg64, Mem.canWrite, Mem.allPerm, hrw1.1]
        rfl
      have hx1_1 : s1.readReg64 (.gpr 1#5) = rb.x1 := by
        rcases hrt with rfl | rfl <;> exact hx1
      have hrt_1 : s1.readReg64 (.gpr rt) = bIn.zeroExtend 64 := by
        rcases hrt with rfl | rfl <;> rfl
      have hut1 : s1.untagDataAddr rb.x1 = rb.x1 :=
        hut_of_lt s1 rb.x1 (hva rb.x1 (by simp [hrw1.1, Option.mapped]))
      have hs2_eq : execInstPure (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)) s1 =
          (s1.setMem (s.mem.write8 rb.x1 bIn)).advancePC := by
        have htrunc : (bIn.zeroExtend 64).setWidth 8 = bIn := by bv_omega
        simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          evalAddrMode, Mem.writeSized, hx1_1, BitVec.add_zero, hut1, hcw1,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrt_1]
        change (s1.setMem (s.mem.write8 rb.x1 ((bIn.zeroExtend 64).setWidth 8))).advancePC = _
        rw [htrunc]
      rw [hs2_eq]
      let s2 : State := (s1.setMem (s.mem.write8 rb.x1 bIn)).advancePC
      have hs2_pc : s2.pc = v5SymEntry + 8#64 := by
        dsimp only [s2, CpuState.advancePC, CpuState.setMem]
        rw [hs1_pc]; bv_omega
      have hc2_s2 : memMatchesCodeRanges s2.mem [(v5SymEntry + 8#64, leBytes32 wRet)] := by
        intro p hp i hi
        simp only [List.mem_singleton] at hp; subst hp
        have hCode2 := hc2 i hi
        have hne_c : v5SymEntry + 8#64 + BitVec.ofNat 64 i ≠ rb.x1 := by
          intro hEq
          have hpRx := hCode2.1
          rw [hEq, hrw1.1] at hpRx; cases hpRx
        change (s.mem.write8 rb.x1 bIn).perm _ = _ ∧ (s.mem.write8 rb.x1 bIn).isLazyFree _ = _ ∧
          (s.mem.write8 rb.x1 bIn).read8 _ = _
        simp only [Mem.perm, Mem.isLazyFree, Mem.read8, Mem.write8, hne_c, ↓reduceIte]
        exact hCode2
      have hf2 : Program.pureMem.fetchState s2 = some (.ret (.gpr 30#5)) :=
        fetchState_of_fetchMem
          (by rw [hs2_pc]; exact fetchMem_of_codeWord (by decide) dec_ret (hc2_s2 _ List.mem_cons_self))
          (by rw [hs2_pc]; exact fun i hi => hic2 i hi)
      refine stepReaches_of_pure_inst hrun hf2 (fun h => by cases h) ?_
      refine StepReaches.here ⟨⟨?_, ?_, ?_, ?_⟩, hrun, rfl, rfl, rfl, rfl, ?_, ?_,
        fun _ => Nat.le_refl _⟩
      · rcases hrt with rfl | rfl <;> (rw [← hrb]; rfl)
      · change (s.mem.write8 rb.x1 bIn).readBytes rb.x0 1 = [bIn]
        simp only [Mem.readBytes, Mem.read8, Mem.write8, hne, ↓reduceIte]
        exact congrArg (· :: []) hrw0.2.2
      · change (s.mem.write8 rb.x1 bIn).readBytes rb.x1 1 = [bIn]
        simp only [Mem.readBytes, Mem.read8, Mem.write8, ↓reduceIte]
      · rcases hrt with rfl | rfl <;>
          (rw [← hrb]; simp only [CalleeSavedPreservedFor, MachineRegs.ofState,
            CpuState.advancePC, CpuState.setMem, CpuState.writeReg64, s1]; constructor <;> rfl)
      · intro a ha
        by_cases hax1 : a = rb.x1
        · subst hax1
          change (s.mem.write8 rb.x1 bIn).perm rb.x1 = some Perm.rw ∧
            (s.mem.write8 rb.x1 bIn).isLazyFree rb.x1 = false ∧
            (s.mem.write8 rb.x1 bIn).isAnon rb.x1 = s.mem.isAnon rb.x1
          simp only [Mem.perm, Mem.isLazyFree, Mem.isAnon, Mem.write8, ↓reduceIte]
          have hpw := hrw1.1
          simp only [Mem.perm] at hpw
          cases hc : s.mem.cells rb.x1 with
          | none => rw [hc] at hpw; cases hpw
          | some cell =>
            rcases cell with ⟨mp, _⟩
            cases mp with
            | none => rw [hc] at hpw; cases hpw
            | some pm =>
              rw [hc] at hpw; dsimp only at hpw ⊢
              exact ⟨hpw, rfl, rfl⟩
        · have hax0 : a = rb.x0 := by
            rcases ha with ⟨r, hr, hlt⟩
            simp only [rws, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · have h0 : (a - rb.x0).toNat = 0 := by
                simp only [List.length_cons, List.length_nil] at hlt; omega
              have hbv : a - rb.x0 = 0#64 := BitVec.eq_of_toNat_eq h0
              rw [← BitVec.sub_add_cancel a rb.x0, hbv, BitVec.zero_add]
            · have h0 : (a - rb.x1).toNat = 0 := by
                simp only [List.length_cons, List.length_nil] at hlt; omega
              have hbv : a - rb.x1 = 0#64 := BitVec.eq_of_toNat_eq h0
              exact absurd (by rw [← BitVec.sub_add_cancel a rb.x1, hbv, BitVec.zero_add]) hax1
          subst hax0
          change (s.mem.write8 rb.x1 bIn).perm rb.x0 = some Perm.rw ∧
            (s.mem.write8 rb.x1 bIn).isLazyFree rb.x0 = false ∧
            (s.mem.write8 rb.x1 bIn).isAnon rb.x0 = s.mem.isAnon rb.x0
          simp only [Mem.perm, Mem.isLazyFree, Mem.isAnon, Mem.write8, hax1, ↓reduceIte]
          exact ⟨hrw0.1, hrw0.2.1, trivial⟩
      · intro a hnot
        have hax1 : a ≠ rb.x1 := by
          intro hEq; subst hEq
          apply hnot
          exact ⟨(rb.x1, [bOut]), by simp [rws], by simp⟩
        change (s.mem.write8 rb.x1 bIn).perm a = s.mem.perm a ∧
          (s.mem.write8 rb.x1 bIn).isLazyFree a = s.mem.isLazyFree a ∧
          (s.mem.write8 rb.x1 bIn).read8 a = s.mem.read8 a ∧
          (s.mem.write8 rb.x1 bIn).isAnon a = s.mem.isAnon a
        simp only [Mem.perm, Mem.isLazyFree, Mem.read8, Mem.isAnon, Mem.write8, hax1, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, trivial⟩
    · intro s' ⟨hpc', hr0, hr1, hpres⟩
      dsimp only [rws]
      simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add,
        hr0, hr1, roRangesSep_nil, rwRangesSep_cons, rwRangesSep_nil, emp_sepConj, sepConj_emp]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (pure_sepConj_intro_left hpc' Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
      refine Entails.trans (pure_sepConj_intro_left hpres Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      exact Entails.rfl
  by_cases hne : rb.x0 = rb.x1
  · have hfalse : (ptsTo rb.x0 .full [bIn] ∗ ptsTo rb.x1 .full [bOut]) ⊢ ⌜False⌝ := by
      rw [← hne]; exact ptsTo_disjoint_full (by simp) (by simp)
    refine Reaches.conseq (P' := ⌜False⌝) ?_ (fun _ => Entails.rfl)
      (Reaches.false_left _ _ _)
    dsimp only [codes, rws]
    simp only [codeRangesSep_cons, codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons,
      rwRangesSep_nil, sepConj_emp, emp_sepConj]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (sepConj_elim_right _ _) hfalse
  · exact hDisj hne

private def copyModelG (inBufs : List (List (BitVec 8))) (_r : Reg) (_n : Nat) : List (BitVec 8) :=
  inBufs.headD []

private theorem copy_side_spec {elfBytes : List (BitVec 8)} {sym : String}
    {wLdr wStr : BitVec 32} {rt : BitVec 5} {img : ElfImage}
    (P : ElfSymParsed elfBytes sym [wLdr, wStr, wRet] img)
    (hdecL : Arm64.decode wLdr = some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)))
    (hdecS : Arm64.decode wStr = some (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)))
    (hrt : rt = 2#5 ∨ rt = 3#5) :
    ∀ s0 : State, FnEntry img v5SymEntry v5CopyIO 0 s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧ spec.sig.stackNeed ≤ 0 ∧
        ((codeAt v5SymEntry (leBytes32 wLdr) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wStr) ∗
          codeAt (v5SymEntry + 8#64) (leBytes32 wRet)) ⊢ FnSpecAt (fun _ => False) v5SymEntry spec) ∧
        (∀ rb', AtomSep.SepNoStop (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep v5CopyIO s0 ∗ writableSep img ⊢ |==> spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr → sf.status = .Running → CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ v5CopyIO.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = copyModelG (inBufs v5CopyIO s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ v5CopyIO.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ v5CopyIO.ret → (sf.readReg64 r).setWidth w = 0#w)) := by
  intro s0 _
  let bIn := s0.mem.read8 (s0.readReg64 (.gpr 0#5))
  let bOut := s0.mem.read8 (s0.readReg64 (.gpr 1#5))
  refine ⟨copyU8CallSpec bIn bOut, rfl, Nat.le_refl _,
    copyU8_fnSpecAt wLdr wStr rt hdecL hdecS hrt bIn bOut,
    fun _ => by dsimp only [copyU8CallSpec]; infer_instance, ?_, ?_⟩
  · dsimp only [bufSep, writableSep, sepAll, v5CopyIO, ArgKind.size, copyU8CallSpec,
      CallSig.c, CallSig.readArgs, RegLoc.gprs, List.finRange, List.take, List.map,
      RegLoc.read, readGpr8, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      MachineRegs.ofState, bIn, bOut]
    rw [P.hNoRw]
    simp only [List.map_nil, sepAll, sepConj_emp, Mem.readBytes, List.ofFn_succ, List.ofFn_zero]
    exact bupd_intro _
  · intro sf _ _ _ _ hhold
    dsimp only [copyU8CallSpec, CallSig.c, CallSig.readArgs, CallSig.readRets, RegLoc.gprs,
      List.finRange, List.take, List.map, RegLoc.read, readGpr8, CallSpec.a64,
      CallSpec.listGetD, AbiVal.as64, MachineRegs.ofState] at hhold
    have hOut : sf.mem.readBytes (s0.readReg64 (.gpr 1#5)) 1 = [bIn] :=
      readBytes_of_ptsTo_full_sole (hhold.entails (sepConj_elim_right _ _))
    have hIn : sf.mem.readBytes (s0.readReg64 (.gpr 0#5)) 1 = [bIn] :=
      readBytes_of_ptsTo_full_sole (hhold.entails (sepConj_elim_left _ _))
    refine ⟨fun r k hm hk => ?_, fun r k hm hk => ?_, fun _ _ hm => by simp [v5CopyIO] at hm⟩
    · simp only [v5CopyIO, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hk
      · simpa [copyModelG, inBufs, v5CopyIO, ArgKind.isIn, ArgKind.size,
          Mem.readBytes, bIn] using hOut
    · simp only [v5CopyIO, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [ArgKind.size, Mem.readBytes, bIn] using hIn
      · cases hk

private theorem copy_ctx_of_parsed {elfBytes : List (BitVec 8)} {sym : String}
    {wLdr wStr : BitVec 32} {img : ElfImage}
    (P : ElfSymParsed elfBytes sym [wLdr, wStr, wRet] img) :
    ∀ m, ElfCodeLoaded img m →
      memPool m (elfFrozenDom img) ⊢ |==>
        (codeAt v5SymEntry (leBytes32 wLdr) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wStr) ∗
         codeAt (v5SymEntry + 8#64) (leBytes32 wRet)) :=
  fun _ hm => Entails.trans
    (memPool_elfFrozenDom_sep hm (carve_word_from_frozen P hm (idx := 0) rfl)
      (memPool_elfFrozenDom_sep hm (carve_word_from_frozen P hm (idx := 1) rfl)
        (carve_word_from_frozen P hm (idx := 2) rfl)))
    (bupd_intro _)

/-- Test 2: Same-symbol `FnEquiv` (`copy_u8`) with `inBuf 1` + `outBuf 1` via
    `fnEquiv_of_fnSpecAt_fast`. -/
public theorem test_v5_fnEquiv_copyU8 :
    FnEquiv v5CopyElfA v5CopyElfB "copy_u8" v5CopyIO 0 0 := by
  obtain ⟨_, PA⟩ := elfSymParsed_of_ok copyOkA
  obtain ⟨_, PB⟩ := elfSymParsed_of_ok copyOkB
  exact fnEquiv_of_fnSpecAt_fast copyModelG (R := fun _ _ w => 0#w)
    PA.hParse PA.hSym copyFastA (copy_ctx_of_parsed PA)
    (copy_side_spec PA dec_ldrbW2_X0 dec_strbW2_X1 (Or.inl rfl))
    PB.hParse PB.hSym copyFastB (copy_ctx_of_parsed PB)
    (copy_side_spec PB dec_ldrbW3_X0 dec_strbW3_X1 (Or.inr rfl))

/-- Test 3: Dual-symbol `FnEquivSyms` (`copy_u8` vs `copy_u8_rs`) with `inBuf 1` + `outBuf 1` via
    `fnEquivSyms_of_fnSpecAt_fast`. -/
public theorem test_v5_fnEquivSyms_copyU8 :
    FnEquivSyms v5CopyElfA v5CopyElfB_rs "copy_u8" "copy_u8_rs" v5CopyIO 0 0 := by
  obtain ⟨_, PA⟩ := elfSymParsed_of_ok copyOkA
  obtain ⟨_, PB⟩ := elfSymParsed_of_ok copyOkB_rs
  exact fnEquivSyms_of_fnSpecAt_fast copyModelG (R := fun _ _ w => 0#w)
    PA.hParse PA.hSym copyFastA (copy_ctx_of_parsed PA)
    (copy_side_spec PA dec_ldrbW2_X0 dec_strbW2_X1 (Or.inl rfl))
    PB.hParse PB.hSym copyFastB_rs (copy_ctx_of_parsed PB)
    (copy_side_spec PB dec_ldrbW3_X0 dec_strbW3_X1 (Or.inr rfl))

end Equivalence.Testing.V5FnEquivTest
