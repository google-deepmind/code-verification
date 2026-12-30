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
import ProofLib.Arm64.Logic.Hoare
import ProofLib.Arm64.BV.MemEval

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
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl)
    (hnext : StepReaches Program.pureMem done (execInstPure inst s)) :
    StepReaches Program.pureMem done s :=
  have heq : execInst inst s = .det (execInstPure inst s) := by
    unfold execInst; rw [hmov]; exact hdet
  StepReaches.step hrun
    ⟨execInstPure inst s, Step.exec hrun hfetch hnotSvc (by rw [heq]; rfl)⟩ fun s' hs => by
    cases hs with
    | exec _ hF _ hrel =>
      rw [hfetch] at hF; injection hF with hi; subst hi
      rw [heq] at hrel; dsimp only [ExecResult.Rel] at hrel; subst hrel; exact hnext
    | exec_svc _ hF _ _ => rw [hfetch] at hF; injection hF with hi; exact absurd hi hnotSvc
    | exec_svc_movprfx _ hF _ => rw [hfetch] at hF; injection hF with hi; exact absurd hi hnotSvc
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
  let ctx : SepProp :=
    codeAt v5SymEntry (leBytes32 wAdd) ∗ codeAt (v5SymEntry + 4#64) (leBytes32 wRet)
  let sum32 : BitVec 32 := rb.x0.setWidth 32 + rb.x1.setWidth 32
  let rb1 : MachineRegs := { rb with x0 := sum32.zeroExtend 64 }
  have hevalAdd :
      evalPureInstr? v5SymEntry (.addSubShift .W32 .ADD (.gpr 0#5) rn rm .LSL 0) rb =
        some (v5SymEntry + 4#64, rb1) := by
    have hsum : (rb.readReg64 rn).setWidth 32 + (rb.readReg64 rm).setWidth 32 = sum32 := hcomm rb
    rcases hrn with rfl | rfl <;> rcases hrm with rfl | rfl <;>
      · simp only [evalPureInstr?, evalAddSubShiftPure, MachineRegs.readReg64, MachineRegs.readReg32,
          MachineRegs.readReg, MachineRegs.writeReg, shiftVal, shift32, evalAddSubNoCarry,
          Nat.zero_mod, BitVec.shiftLeft_zero] at hsum ⊢
        change some (v5SymEntry + 4#64, { rb with x0 := _ }) = some (v5SymEntry + 4#64, rb1)
        dsimp only [rb1]
        congr 3
        rw [← hsum]; bv_omega
  have hevalRet : evalPureInstr? (v5SymEntry + 4#64) (.ret (.gpr 30#5)) rb1 = some (rb.x30, rb1) := rfl
  change Reaches _ _ (ctx ∗ regsOwn rb) _
  rw [← sepConj_emp (regsOwn rb)]
  refine Reaches.step_pure_in_ctx (ctx := ctx) (R := emp)
    (sepConj_elim_left _ _) (by decide) hdec hevalAdd ?_
  refine Reaches.step_pure_in_ctx (ctx := ctx) (R := emp)
    (sepConj_elim_right _ _) (by decide) dec_ret hevalRet ?_
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (Reaches.refl_post _ _ _)
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [sepConj_emp]
  refine Entails.trans (pure_sepConj_intro_left (rfl : rb.x30 = rb.x30) Entails.rfl) ?_
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  have hpres : CalleeSavedPreservedFor .sysv rb rb1 := by
    simp only [CalleeSavedPreservedFor, rb1]; constructor <;> rfl
  have hx0 : rb1.x0.setWidth 32 = sum32 := by
    change (sum32.zeroExtend 64).setWidth 32 = sum32; bv_omega
  refine Entails.trans (pure_sepConj_intro_left hpres Entails.rfl) ?_
  refine sepConj_mono Entails.rfl ?_
  rw [emp_sepConj]
  exact pure_sepConj_intro_right hx0 Entails.rfl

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
  let ctx : SepProp :=
    codeAt v5SymEntry (leBytes32 wLdr) ∗
    codeAt (v5SymEntry + 4#64) (leBytes32 wStr) ∗
    codeAt (v5SymEntry + 8#64) (leBytes32 wRet)
  let rb1 : MachineRegs := rb.writeReg64 (.gpr rt) (bIn.zeroExtend 64)
  have hcode0 : ctx ⊢ codeAt v5SymEntry (leBytes32 wLdr) := sepConj_elim_left _ _
  have hcode1 : ctx ⊢ codeAt (v5SymEntry + 4#64) (leBytes32 wStr) :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hcode2 : ctx ⊢ codeAt (v5SymEntry + 8#64) (leBytes32 wRet) :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hspL : checkMemSPAligned (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)) rb = true := rfl
  have hadL : evalMemReadAddr? v5SymEntry (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)) rb =
      some (rb.x0, 1) := by
    simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr]
  have hfinL : evalMemReadFinish? v5SymEntry (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr 0#5) 0#64)) rb [bIn] =
      some (v5SymEntry + 4#64, rb1) := by
    have hval : ((decodeMemSizedPure .B8 false [bIn] 0).truncate 32).zeroExtend 64 = bIn.zeroExtend 64 := by
      simp only [decodeMemSizedPure, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte]
      bv_omega
    rcases hrt with rfl | rfl <;>
      · change some (v5SymEntry + 4#64,
          rb.writeReg64 _ (((decodeMemSizedPure .B8 false [bIn] 0).truncate 32).zeroExtend 64)) = _
        rw [hval]
  have hspS : checkMemSPAligned (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)) rb1 = true := rfl
  have hevalS : evalMemWrite? (v5SymEntry + 4#64) (.str .B8 (.gpr rt) (.Offset (.gpr 1#5) 0#64)) rb1 =
      some (rb.x1, [bIn], v5SymEntry + 8#64, rb1) := by
    have hbs : encodeMemSizedPure .B8 (bIn.zeroExtend 64) = [bIn] := by
      simp only [encodeMemSizedPure]
      congr 1; bv_omega
    rcases hrt with rfl | rfl <;>
      · change some (rb.x1 + 0#64, encodeMemSizedPure .B8 (bIn.zeroExtend 64),
          v5SymEntry + 4#64 + 4#64, rb1) = _
        rw [hbs, BitVec.add_zero]; rfl
  have hevalRet : evalPureInstr? (v5SymEntry + 8#64) (.ret (.gpr 30#5)) rb1 = some (rb.x30, rb1) := by
    rcases hrt with rfl | rfl <;> rfl
  refine Reaches.step_evalMemRead_in_ctx (ctx := ctx) (R := ptsTo rb.x1 .full [bOut])
    hcode0 (by decide) hdecL hspL hadL rfl hfinL ?_
  refine Reaches.conseq (P' := ctx ∗ regsOwn rb1 ∗ ptsTo rb.x1 .full [bOut] ∗ ptsTo rb.x0 .full [bIn])
    (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.step_evalMemWrite_ptsTo_in_ctx (ctx := ctx) (R := ptsTo rb.x0 .full [bIn])
    hcode1 (by decide) hdecS hspS hevalS rfl ?_
  refine Reaches.step_pure_in_ctx (ctx := ctx)
    (R := ptsTo rb.x1 .full [bIn] ∗ ptsTo rb.x0 .full [bIn])
    hcode2 (by decide) dec_ret hevalRet ?_
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (Reaches.refl_post _ _ _)
  have hpres : CalleeSavedPreservedFor .sysv rb rb1 := by
    rcases hrt with rfl | rfl <;>
      · simp only [CalleeSavedPreservedFor, rb1, MachineRegs.writeReg64]; constructor <;> rfl
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (pure_sepConj_intro_left (rfl : rb.x30 = rb.x30) Entails.rfl) ?_
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans (pure_sepConj_intro_left hpres Entails.rfl) ?_
  refine sepConj_mono Entails.rfl ?_
  rw [emp_sepConj]
  sep_perm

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
