/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs

/-!
# Transparent `execve(2)` Stack Geometry & `scanAuxvPairs` (`StartupCli.StackGeom`)

Pure C-string packing, initial-stack frame bounds, and `transparentAuxvEntries` tag-lookup lemmas
for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom

open Arm64 ProofLib
open Arm64.Process (ProcessInputs AuxvValid alignUp16 packCStringList argBytes argLimit
  ARG_MAX STK_LIM STACK_BASE_MIN TASK_SIZE)
open AtomSep.Process (platformCStringBytes execveStackBaseNat execveStackBase scanAuxvPairs
  scanAuxvPairs_of_not_mem scanAuxvPairs_of_mem_pairwise)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrTotalBytes cstrFlatBytes cstrAddrsFrom
  transparentUpperRawLen transparentInfoLen transparentInfoBaseNat
  transparentRandomAddr transparentPlatformAddr transparentArgvStrBase transparentArgvAddrs
  transparentEnvpStrBase transparentEnvpAddrs transparentExecfnAddr
  transparentFixedAuxvEntries transparentAuxvEntries transparentTableWordCount
  transparentInitialSpNat transparentInitialSp transparentTableWords transparentInfoBytes
  transparentFrameBytes)

/-! ## 1. Pure C-String Packing & `transparentFrameBytes` Arithmetic -/

theorem bv_toNat_ofNat_lt {w x : Nat} (hx : x < 2 ^ w) :
    (BitVec.ofNat w x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem alignUp16_bounds (n : Nat) :
    n ≤ alignUp16 n ∧ alignUp16 n ≤ n + 15 ∧ alignUp16 n % 16 = 0 := by
  unfold alignUp16; omega

private theorem argLimit_le_quarter {sz : Nat} (hsz : STK_LIM ≤ sz) :
    argLimit sz ≤ sz / 4 := by
  unfold argLimit ARG_MAX STK_LIM at *; omega

private theorem foldl_cstr_len_paren (strs : List (List (BitVec 8))) (acc : Nat) :
    strs.foldl (fun n s => n + (s.length + 1)) acc = acc + cstrTotalBytes strs := by
  induction strs generalizing acc with
  | nil => simp [cstrTotalBytes]
  | cons s ss ih => simp only [List.foldl_cons, cstrTotalBytes]; rw [ih]; omega

private theorem foldl_cstr_len_flat (strs : List (List (BitVec 8))) (acc : Nat) :
    strs.foldl (fun n s => n + s.length + 1) acc = acc + cstrTotalBytes strs := by
  induction strs generalizing acc with
  | nil => simp [cstrTotalBytes]
  | cons s ss ih => simp only [List.foldl_cons, cstrTotalBytes]; rw [ih]; omega

private theorem packCStringList_loop (baseAddr : BitVec 64) (strs : List (List (BitVec 8)))
    (off : Nat) (accBytes : List (BitVec 8)) (accAddrs : List (BitVec 64)) :
    strs.foldl
      (fun (off, accBytes, accAddrs) s =>
        let entry := s ++ [0#8]
        let addr := baseAddr + BitVec.ofNat 64 off
        (off + entry.length, accBytes ++ entry, accAddrs ++ [addr]))
      (off, accBytes, accAddrs) =
    (off + cstrTotalBytes strs,
     accBytes ++ cstrFlatBytes strs,
     accAddrs ++ cstrAddrsFrom baseAddr off strs) := by
  induction strs generalizing off accBytes accAddrs with
  | nil => simp [cstrTotalBytes, cstrFlatBytes, cstrAddrsFrom]
  | cons s ss ih =>
    rw [List.foldl_cons]; dsimp only; rw [ih]
    simp only [List.length_append, List.length_singleton, cstrTotalBytes, cstrFlatBytes,
      cstrAddrsFrom, List.append_assoc, List.singleton_append]
    congr 1; omega

theorem packCStringList_eq (baseAddr : BitVec 64) (strs : List (List (BitVec 8))) :
    packCStringList baseAddr strs =
      (cstrTotalBytes strs, cstrFlatBytes strs, cstrAddrsFrom baseAddr 0 strs) := by
  unfold packCStringList; rw [packCStringList_loop]; simp

theorem length_cstrFlatBytes (strs : List (List (BitVec 8))) :
    (cstrFlatBytes strs).length = cstrTotalBytes strs := by
  induction strs with
  | nil => rfl
  | cons s ss ih =>
    simp only [cstrFlatBytes, cstrTotalBytes, List.length_append, List.length_singleton, ih]

theorem length_cstrAddrsFrom (baseAddr : BitVec 64) (off : Nat) (strs : List (List (BitVec 8))) :
    (cstrAddrsFrom baseAddr off strs).length = strs.length := by
  induction strs generalizing off with
  | nil => rfl
  | cons s ss ih => simp [cstrAddrsFrom, ih]

theorem cstrFlatBytes_split_getElem (baseAddr : BitVec 64) (off : Nat)
    (strs : List (List (BitVec 8))) {i : Nat} (hi : i < strs.length) :
    ∃ pre post : List (BitVec 8),
      cstrFlatBytes strs = pre ++ (strs[i] ++ [0#8]) ++ post ∧
      (cstrAddrsFrom baseAddr off strs)[i]'(by rw [length_cstrAddrsFrom]; exact hi) =
        baseAddr + BitVec.ofNat 64 (off + pre.length) ∧
      pre.length + (strs[i].length + 1) + post.length = cstrTotalBytes strs := by
  induction strs generalizing off i with
  | nil => cases hi
  | cons s ss ih =>
    cases i with
    | zero =>
      exact ⟨[], cstrFlatBytes ss, by simp [cstrFlatBytes], by simp [cstrAddrsFrom],
        by simp [cstrTotalBytes, length_cstrFlatBytes]⟩
    | succ j =>
      have hj : j < ss.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨pre', post', hflat, haddr, hlen⟩ := ih (off + (s.length + 1)) hj
      refine ⟨(s ++ [0#8]) ++ pre', post', ?_, ?_, ?_⟩
      · simp only [cstrFlatBytes, List.getElem_cons_succ, List.append_assoc] at hflat ⊢
        rw [hflat]
      · simp only [cstrAddrsFrom, List.getElem_cons_succ]; rw [haddr]; congr 1
        apply congrArg (BitVec.ofNat 64); simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.getElem_cons_succ, cstrTotalBytes, List.length_append, List.length_singleton]; omega

theorem length_transparentArgvAddrs (inputs : ProcessInputs) :
    (transparentArgvAddrs inputs).length = inputs.argv.length := by
  unfold transparentArgvAddrs; rw [packCStringList_eq]; exact length_cstrAddrsFrom _ _ _

theorem length_transparentEnvpAddrs (inputs : ProcessInputs) :
    (transparentEnvpAddrs inputs).length = inputs.envp.length := by
  unfold transparentEnvpAddrs; rw [packCStringList_eq]; exact length_cstrAddrsFrom _ _ _

theorem length_transparentAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length =
      18 + inputs.init.auxv.extra.length := by
  simp [transparentAuxvEntries, transparentFixedAuxvEntries]; omega

theorem length_flatMap_pair_words (ps : List (BitVec 64 × BitVec 64)) :
    (ps.flatMap fun (t, v) => [t, v]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

theorem length_flatMap_bytesLE8 (ws : List (BitVec 64)) :
    (ws.flatMap (Obj.bytesLE 8)).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, AtomSep.Pure.bytesLE_length, ih]; omega

theorem length_transparentTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (transparentTableWords inputs phdrAddr phent phnum entryAddr).length =
      transparentTableWordCount inputs := by
  unfold transparentTableWords transparentTableWordCount
  have haux :
      (List.flatMap (fun (x : BitVec 64 × BitVec 64) => [x.1, x.2])
        (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
          [(Arm64.Process.AuxvTag.null, 0#64)])).length =
      2 * (19 + inputs.init.auxv.extra.length) := by
    rw [length_flatMap_pair_words, List.length_append, length_transparentAuxvEntries]; simp; omega
  have hunp :
      ([BitVec.ofNat 64 inputs.argv.length] ++ transparentArgvAddrs inputs ++ [0#64] ++
        transparentEnvpAddrs inputs ++ [0#64] ++
        List.flatMap (fun (x : BitVec 64 × BitVec 64) => [x.1, x.2])
          (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
            [(Arm64.Process.AuxvTag.null, 0#64)])).length =
      3 + inputs.argv.length + inputs.envp.length + 2 * (19 + inputs.init.auxv.extra.length) := by
    simp only [List.length_append, List.length_singleton, length_transparentArgvAddrs,
      length_transparentEnvpAddrs, haux]; omega
  dsimp only; rw [hunp]
  cases ((3 + inputs.argv.length + inputs.envp.length +
      2 * (19 + inputs.init.auxv.extra.length)) % 2 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, hunp]
  · simp only [↓reduceIte, hunp]

theorem transparentTableWordCount_even (inputs : ProcessInputs) :
    transparentTableWordCount inputs % 2 = 0 := by
  unfold transparentTableWordCount; dsimp only; split
  · rename_i h; exact beq_iff_eq.mp h
  · rename_i h; simp only [Bool.not_eq_true] at h
    have hne : _ ≠ 0 := beq_eq_false_iff_ne.mp h; omega

theorem length_transparentInfoBytes {inputs : ProcessInputs}
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (transparentInfoBytes inputs).length = transparentInfoLen inputs := by
  unfold transparentInfoBytes transparentInfoLen transparentUpperRawLen
  dsimp only
  have h1 := (alignUp16_bounds (platformCStringBytes.length +
    inputs.argv.foldl (fun n s => n + s.length + 1) 0 +
    inputs.envp.foldl (fun n s => n + s.length + 1) 0 +
    (inputs.execfn ++ [0#8]).length + (List.replicate 8 0#8).length)).1
  rw [packCStringList_eq, packCStringList_eq]
  simp only [List.length_append, hrand, List.length_replicate,
    length_cstrFlatBytes, platformCStringBytes, List.length_cons, List.length_nil] at h1 ⊢
  rw [foldl_cstr_len_flat, foldl_cstr_len_flat] at h1 ⊢
  omega

theorem length_transparentFrameBytes {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (transparentFrameBytes inputs phdrAddr phent phnum entryAddr).length =
      8 * transparentTableWordCount inputs + transparentInfoLen inputs := by
  unfold transparentFrameBytes
  rw [List.length_append, length_flatMap_bytesLE8, length_transparentTableWords,
    length_transparentInfoBytes hrand]

theorem transparent_frame_budget {inputs : ProcessInputs} (hv : inputs.Valid) :
    8 * transparentTableWordCount inputs + transparentInfoLen inputs ≤
      479 + inputs.init.stackSize / 4 ∧
    479 + inputs.init.stackSize / 4 + 0x5ff000 ≤ inputs.init.stackSize := by
  rcases hv with ⟨hargs, ⟨hauxv, hstk⟩, _⟩
  have htot := hargs.total; have hextra := hauxv.extra_le
  have hfloor := hstk.size_floor; have hlim := argLimit_le_quarter hfloor
  have harg_eq : argBytes inputs =
      (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp +
        8 * (inputs.argv.length + inputs.envp.length) := by
    unfold argBytes; rw [foldl_cstr_len_paren, foldl_cstr_len_paren]; omega
  have hraw : transparentUpperRawLen inputs =
      16 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold transparentUpperRawLen platformCStringBytes
    rw [foldl_cstr_len_flat, foldl_cstr_len_flat]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  have hal := alignUp16_bounds (transparentUpperRawLen inputs)
  have hinfo : transparentInfoLen inputs ≤
      47 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold transparentInfoLen; omega
  have htw : transparentTableWordCount inputs ≤ 54 + inputs.argv.length + inputs.envp.length := by
    unfold transparentTableWordCount; dsimp only; split <;> omega
  unfold STK_LIM at hfloor; omega

theorem transparent_nat_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    STACK_BASE_MIN ≤ execveStackBaseNat inputs ∧
    execveStackBaseNat inputs + inputs.init.stackSize = inputs.init.stackTop.toNat ∧
    inputs.init.stackTop.toNat ≤ TASK_SIZE ∧
    execveStackBaseNat inputs + 0x5ff000 ≤ transparentInitialSpNat inputs ∧
    transparentInitialSpNat inputs + 8 * transparentTableWordCount inputs = transparentInfoBaseNat inputs ∧
    transparentInfoBaseNat inputs + transparentInfoLen inputs = inputs.init.stackTop.toNat ∧
    (transparentInitialSp inputs).toNat = transparentInitialSpNat inputs ∧
    (execveStackBase inputs).toNat = execveStackBaseNat inputs ∧
    (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs := by
  have hbud := transparent_frame_budget hv
  rcases hv with ⟨_, ⟨_, hstk⟩, _⟩
  have hbase_fl := hstk.base_floor; have hsz_le := hstk.size_aligned.2
  have htop_le := hstk.top_aligned.2; have htask : TASK_SIZE = 2 ^ 48 := rfl
  unfold transparentInitialSp execveStackBase transparentRandomAddr
  unfold execveStackBaseNat transparentInitialSpNat transparentInfoBaseNat at *
  refine ⟨hbase_fl, by omega, htop_le, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact bv_toNat_ofNat_lt (by rw [htask] at htop_le; omega)
  · exact bv_toNat_ofNat_lt (by rw [htask] at htop_le; omega)
  · exact bv_toNat_ofNat_lt (by rw [htask] at htop_le; omega)

theorem transparentInitialSp_aligned16 {inputs : ProcessInputs} (hv : inputs.Valid) :
    (transparentInitialSp inputs).toNat % 16 = 0 := by
  have hb := transparent_nat_bounds hv
  have htop_al : inputs.init.stackTop.toNat % Obj.pageSize = 0 := hv.2.1.2.top_aligned.1
  have hpage : Obj.pageSize = 4096 := rfl; rw [hpage] at htop_al
  have hal16 : transparentInfoLen inputs % 16 = 0 := by
    unfold transparentInfoLen; have := (alignUp16_bounds (transparentUpperRawLen inputs)).2.2; omega
  have hev := transparentTableWordCount_even inputs; omega

theorem transparent_info_addrs_toNat {inputs : ProcessInputs} (hv : inputs.Valid) :
    let raw := transparentUpperRawLen inputs
    let pad := alignUp16 raw - raw
    raw = 16 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp ∧
    transparentInfoLen inputs = 16 + pad + raw ∧
    (transparentPlatformAddr inputs).toNat = transparentInfoBaseNat inputs + (16 + pad) ∧
    (transparentArgvStrBase inputs).toNat = transparentInfoBaseNat inputs + (16 + pad + 8) ∧
    (transparentEnvpStrBase inputs).toNat =
      transparentInfoBaseNat inputs + (16 + pad + 8 + cstrTotalBytes inputs.argv) ∧
    (transparentExecfnAddr inputs).toNat =
      transparentInfoBaseNat inputs +
        (16 + pad + 8 + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp) := by
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hraw : transparentUpperRawLen inputs =
      16 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold transparentUpperRawLen platformCStringBytes
    rw [foldl_cstr_len_flat, foldl_cstr_len_flat]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  have hal := (alignUp16_bounds (transparentUpperRawLen inputs)).1
  have hinfo : transparentInfoLen inputs =
      16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs) +
        transparentUpperRawLen inputs := by unfold transparentInfoLen; omega
  have hplat : (transparentPlatformAddr inputs).toNat =
      transparentInfoBaseNat inputs +
        (16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs)) := by
    unfold transparentPlatformAddr
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.2.2, bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hargv_b : (transparentArgvStrBase inputs).toNat =
      transparentInfoBaseNat inputs +
        (16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs) + 8) := by
    unfold transparentArgvStrBase; rw [BitVec.toNat_add, hplat]
    change (transparentInfoBaseNat inputs + _ + 8) % 2 ^ 64 = _; omega
  have henvp_b : (transparentEnvpStrBase inputs).toNat =
      transparentInfoBaseNat inputs +
        (16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs) + 8 +
          cstrTotalBytes inputs.argv) := by
    unfold transparentEnvpStrBase
    rw [packCStringList_eq, BitVec.toNat_add, hargv_b, bv_toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; dsimp only; omega
  have hexec_b : (transparentExecfnAddr inputs).toNat =
      transparentInfoBaseNat inputs +
        (16 + (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs) + 8 +
          cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp) := by
    unfold transparentExecfnAddr
    rw [packCStringList_eq, BitVec.toNat_add, henvp_b, bv_toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; dsimp only; omega
  exact ⟨hraw, hinfo, hplat, hargv_b, henvp_b, hexec_b⟩

theorem transparentArgvAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {i : Nat} (hi : i < inputs.argv.length) :
    (transparentArgvAddrs inputs)[i]'(by rw [length_transparentArgvAddrs]; exact hi) ≠ 0#64 := by
  have hb := transparent_nat_bounds hv; have hinfo := transparent_info_addrs_toNat hv
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl; have htask : TASK_SIZE = 2 ^ 48 := rfl
  obtain ⟨pre, post, _, haddr, hlen⟩ :=
    cstrFlatBytes_split_getElem (transparentArgvStrBase inputs) 0 inputs.argv hi
  have hget : (transparentArgvAddrs inputs)[i]'(by rw [length_transparentArgvAddrs]; exact hi) =
      transparentArgvStrBase inputs + BitVec.ofNat 64 pre.length := by
    unfold transparentArgvAddrs; simp only [packCStringList_eq, Nat.zero_add] at haddr ⊢; exact haddr
  rw [hget]; intro hz; have hnat := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, hinfo.2.2.2.1, bv_toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hnat
  simp only [BitVec.toNat_ofNat] at hnat; omega

theorem transparentEnvpAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    (transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj) ≠ 0#64 := by
  have hb := transparent_nat_bounds hv; have hinfo := transparent_info_addrs_toNat hv
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl; have htask : TASK_SIZE = 2 ^ 48 := rfl
  obtain ⟨pre, post, _, haddr, hlen⟩ :=
    cstrFlatBytes_split_getElem (transparentEnvpStrBase inputs) 0 inputs.envp hj
  have hget : (transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj) =
      transparentEnvpStrBase inputs + BitVec.ofNat 64 pre.length := by
    unfold transparentEnvpAddrs; simp only [packCStringList_eq, Nat.zero_add] at haddr ⊢; exact haddr
  rw [hget]; intro hz; have hnat := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, hinfo.2.2.2.2.1, bv_toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hnat
  simp only [BitVec.toNat_ofNat] at hnat; omega

/-! ## 2. `transparentAuxvEntries` Tag Uniqueness & `scanAuxvPairs` -/

private theorem fixedTags_pairwise : Arm64.Process.AuxvTag.fixedTags.Pairwise (· ≠ ·) := by decide

private theorem fixedTags_ne_zero : ∀ t ∈ Arm64.Process.AuxvTag.fixedTags, t ≠ 0#64 := by
  have h : Arm64.Process.AuxvTag.fixedTags.all (· != 0#64) = true := by decide
  exact fun t ht => bne_iff_ne.mp (List.all_eq_true.mp h t ht)

private theorem fixedTags_ne_vdso : ∀ t ∈ Arm64.Process.AuxvTag.fixedTags, t ≠ 33#64 := by
  have h : Arm64.Process.AuxvTag.fixedTags.all (· != 33#64) = true := by decide
  exact fun t ht => bne_iff_ne.mp (List.all_eq_true.mp h t ht)

theorem transparentAuxvEntries_pairwise_tags {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ((transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst).Pairwise (· ≠ ·) := by
  have hmap : (transparentFixedAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      Arm64.Process.AuxvTag.fixedTags := rfl
  rw [transparentAuxvEntries, List.map_append, hmap, List.pairwise_append]
  refine ⟨fixedTags_pairwise, hauxv.extra_fresh.1, fun x hx y hy hxy => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  exact (hauxv.extra_fresh.2 e he).1 (hxy ▸ hx)

theorem transparentAuxvEntries_tag_ne_zero {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ transparentAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 0#64 := by
  have hmap : (transparentFixedAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      Arm64.Process.AuxvTag.fixedTags := rfl
  intro p hp; rcases List.mem_append.mp hp with hfix | hext
  · exact fixedTags_ne_zero p.1 (hmap ▸ List.mem_map_of_mem hfix)
  · exact (hauxv.extra_fresh.2 p hext).2

theorem transparentAuxvEntries_no_vdso {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ transparentAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 33#64 := by
  have hmap : (transparentFixedAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst =
      Arm64.Process.AuxvTag.fixedTags := rfl
  intro p hp; rcases List.mem_append.mp hp with hfix | hext
  · exact fixedTags_ne_vdso p.1 (hmap ▸ List.mem_map_of_mem hfix)
  · exact hauxv.no_vdso p hext

theorem scanAuxvPairs_transparentAuxvEntries {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
    scanAuxvPairs pairs Arm64.Process.AuxvTag.null     = 0#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phdr     = phdrAddr ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phent    = BitVec.ofNat 64 phent ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phnum    = BitVec.ofNat 64 phnum ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.pagesz   = 4096#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.uid      = inputs.init.auxv.uid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.euid     = inputs.init.auxv.euid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.gid      = inputs.init.auxv.gid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.egid     = inputs.init.auxv.egid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.hwcap    = inputs.init.auxv.hwcap ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.secure   = 0#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.random   = transparentRandomAddr inputs ∧
    scanAuxvPairs pairs 33#64                          = 0#64 ∧
    inputs.init.auxv.uid = inputs.init.auxv.euid ∧
    inputs.init.auxv.gid = inputs.init.auxv.egid := by
  have hpw := transparentAuxvEntries_pairwise_tags phdrAddr phent phnum entryAddr hauxv
  have hnz := transparentAuxvEntries_tag_ne_zero phdrAddr phent phnum entryAddr hauxv
  have hvd := transparentAuxvEntries_no_vdso phdrAddr phent phnum entryAddr hauxv
  have hsec := hauxv.nonsecure
  dsimp only
  refine ⟨scanAuxvPairs_of_not_mem hnz,
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries, Obj.pageSize]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    hsec ▸ scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_mem_pairwise hpw (by simp [transparentAuxvEntries, transparentFixedAuxvEntries]),
    scanAuxvPairs_of_not_mem hvd,
    hauxv.no_setugid.1, hauxv.no_setugid.2⟩

end LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
