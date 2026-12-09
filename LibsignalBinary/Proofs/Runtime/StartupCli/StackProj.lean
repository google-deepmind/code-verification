/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom

/-!
# `TransparentExecveStackLayout` Persistent Projections (`StartupCli.StackProj`)

Persistent `.discarded` slice and word projections (`argc`, `argv`, `envp`, `auxv`, `AT_RANDOM`,
`argv[0]`) from `TransparentExecveStackLayout` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StackProj

open Arm64 ProofLib
open Arm64.Process (ProcessInputs alignUp16 TASK_SIZE)
open AtomSep (Dfrac Entails ptsTo ptsToU64 ptsToU32 ptsTo_append ptsToU64_split32
  affine_elim pure_intro pure_sepConj_intro_left pure_sepConj_elim_left assert_pure_left
  sepConj_elim_left sepConj_elim_right sepAnd_intro pers_and_eq_sepConj sepExists_intro)
open AtomSep.Process (platformCStringBytes execveArgvPtr execveEnvpPtr execveAuxvPtr
  argv_envp_count_bounds argv_no_nul)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrFlatBytes cstrAddrsFrom
  transparentUpperRawLen transparentRandomAddr transparentPlatformAddr transparentArgvStrBase
  transparentArgvAddrs transparentEnvpAddrs transparentAuxvEntries transparentTableWordCount
  transparentInitialSp transparentTableWords transparentInfoBytes transparentFrameBytes
  TransparentExecveStackLayout)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom (
  bv_toNat_ofNat_lt packCStringList_eq length_cstrAddrsFrom cstrFlatBytes_split_getElem
  length_transparentArgvAddrs length_transparentEnvpAddrs
  length_flatMap_pair_words length_flatMap_bytesLE8 length_transparentTableWords
  length_transparentInfoBytes transparent_frame_budget transparent_nat_bounds
  transparentInitialSp_aligned16 transparentArgvAddr_ne_zero)

theorem ptsTo_mid (base : BitVec 64) (dq : Dfrac) {bs pre mid post : List (BitVec 8)}
    (hbs : bs = pre ++ mid ++ post) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 pre.length) dq mid := by
  subst hbs; simp only [List.length_append] at hlen
  rw [List.append_assoc, ptsTo_append (by simp only [List.length_append]; omega), ptsTo_append (by omega)]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem ptsTo_flatMap_word {base : BitVec 64} {dq : Dfrac}
    {ws : List (BitVec 64)} {idx : Nat} (hidx : idx < ws.length) (hlen : 8 * ws.length ≤ 2 ^ 64) :
    ptsTo base dq (ws.flatMap (Obj.bytesLE 8)) ⊢
      ptsToU64 (base + BitVec.ofNat 64 (8 * idx)) dq ws[idx] := by
  have hsplit : ws.flatMap (Obj.bytesLE 8) =
      (ws.take idx).flatMap (Obj.bytesLE 8) ++ leBytes64 ws[idx] ++
        (ws.drop (idx + 1)).flatMap (Obj.bytesLE 8) := by
    conv => lhs; rw [← List.take_append_drop idx ws]
    rw [List.drop_eq_getElem_cons hidx, List.flatMap_append, List.flatMap_cons,
      AtomSep.Pure.leBytes64_eq_bytesLE, List.append_assoc]
  have hpre_len : ((ws.take idx).flatMap (Obj.bytesLE 8)).length = 8 * idx := by
    rw [length_flatMap_bytesLE8, List.length_take_of_le (Nat.le_of_lt hidx)]
  have htot_len : (ws.flatMap (Obj.bytesLE 8)).length ≤ 2 ^ 64 := by
    rw [length_flatMap_bytesLE8]; exact hlen
  have hmid := ptsTo_mid base dq hsplit htot_len; rwa [hpre_len] at hmid

private theorem flatMap_pair_getElem (ps : List (BitVec 64 × BitVec 64)) {m : Nat}
    (hm : m < ps.length) :
    (ps.flatMap fun (t, v) => [t, v])[2 * m]'(by rw [length_flatMap_pair_words]; omega) = ps[m].1 ∧
    (ps.flatMap fun (t, v) => [t, v])[2 * m + 1]'(by rw [length_flatMap_pair_words]; omega) = ps[m].2 := by
  induction ps generalizing m with
  | nil => cases hm
  | cons p rest ih =>
    cases m with
    | zero => simp
    | succ m' =>
      obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hm)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen2 : ([p.1, p.2] : List (BitVec 64)).length = 2 := rfl
      exact ⟨by rw [List.getElem_append_right (by omega)]; simpa [hlen2, show 2 * (m' + 1) - 2 = 2 * m' by omega] using h1,
             by rw [List.getElem_append_right (by omega)]; simpa [hlen2, show 2 * (m' + 1) + 1 - 2 = 2 * m' + 1 by omega] using h2⟩

private theorem transparentTableWords_unpadded_prefix (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    let hdr := [BitVec.ofNat 64 inputs.argv.length] ++ transparentArgvAddrs inputs ++ [0#64] ++
      transparentEnvpAddrs inputs ++ [0#64]
    let auxPairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)]
    let unpadded := hdr ++ auxPairs.flatMap (fun (t, v) => [t, v])
    ∃ padWs, transparentTableWords inputs phdrAddr phent phnum entryAddr = unpadded ++ padWs := by
  dsimp only; unfold transparentTableWords; dsimp only; split
  · exact ⟨[], by simp⟩
  · exact ⟨[0#64], rfl⟩

theorem valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = transparentInitialSp inputs ∧ sp.toNat % 16 = 0⌝ := by
  unfold TransparentExecveStackLayout
  refine pure_sepConj_elim_left fun ⟨hv, hsp⟩ => ?_
  exact Entails.trans (affine_elim _) (pure_intro ⟨hv, hsp, hsp ▸ transparentInitialSp_aligned16 hv⟩)

theorem table_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo sp .discarded
        ((transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)) := by
  unfold TransparentExecveStackLayout transparentFrameBytes
  refine pure_sepConj_elim_left fun ⟨hv, _⟩ => ?_
  have hbud := transparent_frame_budget hv
  have hstk_le : inputs.init.stackSize ≤ TASK_SIZE :=
    Nat.le_trans hv.2.1.2.size_aligned.2 hv.2.1.2.top_aligned.2
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hlen :
      ((transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)).length +
        (transparentInfoBytes inputs).length ≤ 2 ^ 64 := by
    rw [length_flatMap_bytesLE8, length_transparentTableWords, length_transparentInfoBytes hv.2.1.1.random16]
    omega
  rw [ptsTo_append hlen]; exact sepConj_elim_left _ _

theorem info_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded (transparentInfoBytes inputs) := by
  unfold TransparentExecveStackLayout transparentFrameBytes
  refine pure_sepConj_elim_left fun ⟨hv, hsp⟩ => ?_; subst hsp
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  have htbl_len :
      ((transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)).length =
        8 * transparentTableWordCount inputs := by
    rw [length_flatMap_bytesLE8, length_transparentTableWords]
  have hlen :
      ((transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)).length +
        (transparentInfoBytes inputs).length ≤ 2 ^ 64 := by
    rw [htbl_len, length_transparentInfoBytes hv.2.1.1.random16]; omega
  have haddr :
      transparentInitialSp inputs + BitVec.ofNat 64 (8 * transparentTableWordCount inputs) =
        transparentRandomAddr inputs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2,
      bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hb.2.2.2.2.1
  rw [ptsTo_append hlen, htbl_len, haddr]; exact sepConj_elim_right _ _

private abbrev unpaddedWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  BitVec.ofNat 64 inputs.argv.length ::
    (transparentArgvAddrs inputs ++
      (0#64 :: (transparentEnvpAddrs inputs ++
        (0#64 :: (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
          [(Arm64.Process.AuxvTag.null, 0#64)]).flatMap (fun (t, v) => [t, v])))))

private theorem unpadded_word_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {idx : Nat} (hidx : idx < (unpaddedWords inputs phdrAddr phent phnum entryAddr).length) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (sp + BitVec.ofNat 64 (8 * idx)) .discarded
        ((unpaddedWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx) := by
  refine Entails.trans (assert_pure_left valid_and_sp) (pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_)
  refine Entails.trans table_ptsTo ?_
  have hbud := transparent_frame_budget hv
  have hstk_le : inputs.init.stackSize ≤ TASK_SIZE :=
    Nat.le_trans hv.2.1.2.size_aligned.2 hv.2.1.2.top_aligned.2
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  obtain ⟨padWs, hws_raw⟩ := transparentTableWords_unpadded_prefix inputs phdrAddr phent phnum entryAddr
  have hws : transparentTableWords inputs phdrAddr phent phnum entryAddr =
      unpaddedWords inputs phdrAddr phent phnum entryAddr ++ padWs := by
    simpa [unpaddedWords, List.append_assoc] using hws_raw
  have hidx_ws : idx < (transparentTableWords inputs phdrAddr phent phnum entryAddr).length := by
    rw [hws, List.length_append]; omega
  have h8len : 8 * (transparentTableWords inputs phdrAddr phent phnum entryAddr).length ≤ 2 ^ 64 := by
    rw [length_transparentTableWords]; omega
  have hget : (transparentTableWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx_ws =
      (unpaddedWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx := by
    simp only [hws]; exact List.getElem_append_left hidx
  rw [← hget]; exact ptsTo_flatMap_word hidx_ws h8len

theorem argc_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) := by
  simpa [unpaddedWords] using unpadded_word_ptsTo (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    (idx := 0) (by simp [unpaddedWords])

theorem argc_ptsToU32 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU32 sp .discarded (BitVec.ofNat 32 inputs.argv.length) := by
  refine Entails.trans (assert_pure_left valid_and_sp) (pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_)
  have hlt := (argv_envp_count_bounds hv).2.2.1
  have hextr : (BitVec.ofNat 64 inputs.argv.length).extractLsb' 0 32 =
      BitVec.ofNat 32 inputs.argv.length := by
    change BitVec.ofNat 32 ((BitVec.ofNat 64 inputs.argv.length).toNat >>> 0) = _
    rw [Nat.shiftRight_zero, bv_toNat_ofNat_lt (by omega)]
  refine Entails.trans argc_ptsTo ?_; rw [ptsToU64_split32, hextr]; exact sepConj_elim_left _ _

theorem argv_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((transparentArgvAddrs inputs)[i]'(by rw [length_transparentArgvAddrs]; exact hi)) := by
  have hidx : i + 1 < (unpaddedWords inputs phdrAddr phent phnum entryAddr).length := by
    simp [unpaddedWords, length_transparentArgvAddrs]; omega
  have h := unpadded_word_ptsTo (sp := sp) hidx
  have haddr : sp + BitVec.ofNat 64 (8 * (i + 1)) = execveArgvPtr sp + BitVec.ofNat 64 (8 * i) := by
    unfold execveArgvPtr; rw [BitVec.add_assoc]; congr 1
    change _ = BitVec.ofNat 64 8 + _; rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hval : (unpaddedWords inputs phdrAddr phent phnum entryAddr)[i + 1]'hidx =
      (transparentArgvAddrs inputs)[i]'(by rw [length_transparentArgvAddrs]; exact hi) := by
    dsimp only [unpaddedWords]
    rw [List.getElem_cons_succ, List.getElem_append_left (by rw [length_transparentArgvAddrs]; exact hi)]
  rwa [haddr, hval] at h

private theorem cstrAddrsFrom_zero (base : BitVec 64) (strs : List (List (BitVec 8)))
    (h0 : 0 < strs.length) :
    (cstrAddrsFrom base 0 strs)[0]'(by rw [length_cstrAddrsFrom]; exact h0) = base := by
  cases strs with
  | nil => simp at h0
  | cons _ _ => simp [cstrAddrsFrom]

private theorem transparentArgvAddrs_zero {inputs : ProcessInputs} (h0 : 0 < inputs.argv.length) :
    (transparentArgvAddrs inputs)[0]'(by rw [length_transparentArgvAddrs]; exact h0) =
      transparentArgvStrBase inputs := by
  have heq : transparentArgvAddrs inputs = cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv := by
    unfold transparentArgvAddrs; rw [packCStringList_eq]
  simp only [heq]; exact cstrAddrsFrom_zero (transparentArgvStrBase inputs) inputs.argv h0

theorem argv0_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp) .discarded (transparentArgvStrBase inputs) := by
  refine Entails.trans (assert_pure_left valid_and_sp) (pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_)
  have h0 : 0 < inputs.argv.length := (argv_envp_count_bounds hv).1
  have h := argv_ptr_ptsTo (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) h0
  simpa [transparentArgvAddrs_zero h0] using h

theorem envp_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded
        ((transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj)) := by
  let idx := (inputs.argv.length + 1 + j) + 1
  have hidx : idx < (unpaddedWords inputs phdrAddr phent phnum entryAddr).length := by
    simp [idx, unpaddedWords, length_transparentArgvAddrs, length_transparentEnvpAddrs]; omega
  have h := unpadded_word_ptsTo (sp := sp) hidx
  have haddr : sp + BitVec.ofNat 64 (8 * idx) = execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j) := by
    unfold execveEnvpPtr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  have hval : (unpaddedWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx =
      (transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj) := by
    dsimp only [idx, unpaddedWords]
    rw [List.getElem_cons_succ, List.getElem_append_right (by rw [length_transparentArgvAddrs]; omega)]
    have hsub : inputs.argv.length + 1 + j - (transparentArgvAddrs inputs).length = j + 1 := by
      rw [length_transparentArgvAddrs]; omega
    simp only [hsub, List.getElem_cons_succ]
    exact List.getElem_append_left (by rw [length_transparentEnvpAddrs]; exact hj)
  rwa [haddr, hval] at h

theorem envp_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length))
        .discarded 0#64 := by
  let idx := (inputs.argv.length + 1 + inputs.envp.length) + 1
  have hidx : idx < (unpaddedWords inputs phdrAddr phent phnum entryAddr).length := by
    simp [idx, unpaddedWords, length_transparentArgvAddrs, length_transparentEnvpAddrs]; omega
  have h := unpadded_word_ptsTo (sp := sp) hidx
  have haddr : sp + BitVec.ofNat 64 (8 * idx) =
      execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length) := by
    unfold execveEnvpPtr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  have hval : (unpaddedWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx = 0#64 := by
    dsimp only [idx, unpaddedWords]
    rw [List.getElem_cons_succ, List.getElem_append_right (by rw [length_transparentArgvAddrs]; omega)]
    have hsub : inputs.argv.length + 1 + inputs.envp.length -
        (transparentArgvAddrs inputs).length = inputs.envp.length + 1 := by
      rw [length_transparentArgvAddrs]; omega
    simp only [hsub, List.getElem_cons_succ,
      List.getElem_append_right (show (transparentEnvpAddrs inputs).length ≤ inputs.envp.length by
        rw [length_transparentEnvpAddrs]; exact Nat.le_refl _)]
    simp [length_transparentEnvpAddrs]
  rwa [haddr, hval] at h

private theorem auxv_pair_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} {m : Nat}
    (hm : m < (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)]).length) :
    let auxPairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)]
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * m)) .discarded auxPairs[m].1 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * m + 8)) .discarded auxPairs[m].2 := by
  intro auxPairs; have hm' : m < auxPairs.length := hm
  have hword : ∀ (w : Nat) (hw : w < (auxPairs.flatMap fun (t, v) => [t, v]).length),
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (8 * w)) .discarded
          ((auxPairs.flatMap fun (t, v) => [t, v])[w]'hw) := by
    intro w hw
    have hw_len : w < 2 * auxPairs.length := by rwa [length_flatMap_pair_words] at hw
    let idx := (inputs.argv.length + 2 + inputs.envp.length + w) + 1
    have hidx : idx < (unpaddedWords inputs phdrAddr phent phnum entryAddr).length := by
      dsimp only [idx, unpaddedWords]
      simp only [List.length_cons, List.length_append, List.length_nil,
        length_transparentArgvAddrs, length_transparentEnvpAddrs, length_flatMap_pair_words]
      dsimp only [auxPairs] at hw_len
      simp only [List.length_append, List.length_cons, List.length_nil] at hw_len; omega
    have h := unpadded_word_ptsTo (sp := sp) hidx
    have haddr : sp + BitVec.ofNat 64 (8 * idx) = execveAuxvPtr sp inputs + BitVec.ofNat 64 (8 * w) := by
      unfold execveAuxvPtr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
    have hval : (unpaddedWords inputs phdrAddr phent phnum entryAddr)[idx]'hidx =
        (auxPairs.flatMap fun (t, v) => [t, v])[w]'hw := by
      dsimp only [idx, unpaddedWords]
      rw [List.getElem_cons_succ, List.getElem_append_right (by rw [length_transparentArgvAddrs]; omega)]
      have hs1 : inputs.argv.length + 2 + inputs.envp.length + w -
          (transparentArgvAddrs inputs).length = (inputs.envp.length + 1 + w) + 1 := by
        rw [length_transparentArgvAddrs]; omega
      simp only [hs1, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [length_transparentEnvpAddrs]; omega)]
      have hs2 : inputs.envp.length + 1 + w - (transparentEnvpAddrs inputs).length = w + 1 := by
        rw [length_transparentEnvpAddrs]; omega
      simp only [hs2, List.getElem_cons_succ]; rfl
    rwa [haddr, hval] at h
  obtain ⟨hfst, hsnd⟩ := flatMap_pair_getElem auxPairs hm'
  have h0 := hword (2 * m) (by rw [length_flatMap_pair_words]; omega)
  have h1 := hword (2 * m + 1) (by rw [length_flatMap_pair_words]; omega)
  rw [hfst, show 8 * (2 * m) = 16 * m by omega] at h0
  rw [hsnd, show 8 * (2 * m + 1) = 16 * m + 8 by omega] at h1
  exact Entails.trans (sepAnd_intro h0 h1) (Entails.of_eq (pers_and_eq_sepConj _ _))

theorem auxv_entry_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {k : Nat} (hk : k < (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length) :
    let e := (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr)[k]'hk
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2 := by
  have hm : k < (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)]).length := by rw [List.length_append]; omega
  have h := auxv_pair_ptsTo (sp := sp) hm
  dsimp only at h ⊢; rwa [List.getElem_append_left hk] at h

theorem auxv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    let n := (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64 := by
  intro n
  have hm : n < (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)]).length := by dsimp only [n]; rw [List.length_append]; simp
  have h := auxv_pair_ptsTo (sp := sp) hm
  dsimp only at h
  have hget : (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr ++
      [(Arm64.Process.AuxvTag.null, 0#64)])[n]'hm = (0#64, 0#64) := by
    rw [List.getElem_append_right (Nat.le_refl n)]; simp [n, Arm64.Process.AuxvTag.null]
  rwa [hget] at h

theorem transparentInfoBytes_eq (inputs : ProcessInputs) :
    let raw := transparentUpperRawLen inputs
    let pad := alignUp16 raw - raw
    transparentInfoBytes inputs =
      inputs.init.auxv.randomBytes ++ List.replicate pad 0#8 ++
        platformCStringBytes ++ cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
        (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8 := by
  dsimp only; unfold transparentInfoBytes; rw [packCStringList_eq, packCStringList_eq]

theorem transparentInfoBytes_len_le {inputs : ProcessInputs} (hv : inputs.Valid) :
    (transparentInfoBytes inputs).length ≤ 2 ^ 64 := by
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  rw [length_transparentInfoBytes hv.2.1.1.random16]; omega

theorem random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded inputs.init.auxv.randomBytes := by
  refine Entails.trans (assert_pure_left valid_and_sp) (pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_)
  refine Entails.trans info_ptsTo ?_
  have hsplit : transparentInfoBytes inputs =
      [] ++ inputs.init.auxv.randomBytes ++
        (List.replicate (alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs) 0#8 ++
          platformCStringBytes ++ cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
          (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [transparentInfoBytes_eq, List.append_assoc]
  simpa using ptsTo_mid (transparentRandomAddr inputs) .discarded hsplit (transparentInfoBytes_len_le hv)

theorem argv0_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ transparentArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (transparentArgvStrBase inputs) .discarded (s0 ++ [0#8]) := by
  refine Entails.trans (assert_pure_left valid_and_sp) (pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_)
  have h0 : 0 < inputs.argv.length := (argv_envp_count_bounds hv).1
  let s0 := inputs.argv[0]'h0
  let pad := alignUp16 (transparentUpperRawLen inputs) - transparentUpperRawLen inputs
  have hsplit1 : transparentInfoBytes inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate pad 0#8 ++ platformCStringBytes) ++
        cstrFlatBytes inputs.argv ++
        (cstrFlatBytes inputs.envp ++ (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [transparentInfoBytes_eq, pad, List.append_assoc]
  have hpre1 : (inputs.init.auxv.randomBytes ++ List.replicate pad 0#8 ++
      platformCStringBytes).length = (16 + pad) + 8 := by
    simp [hv.2.1.1.random16, platformCStringBytes]; omega
  have haddr1 : transparentRandomAddr inputs + BitVec.ofNat 64 ((16 + pad) + 8) =
      transparentArgvStrBase inputs := by
    unfold transparentArgvStrBase transparentPlatformAddr
    rw [BitVec.add_assoc]; congr 1; change _ = _ + BitVec.ofNat 64 8; rw [← BitVec.ofNat_add]
  have hblk := Entails.trans
    (info_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr))
    (ptsTo_mid (transparentRandomAddr inputs) .discarded hsplit1 (transparentInfoBytes_len_le hv))
  rw [hpre1, haddr1] at hblk
  obtain ⟨pre, post, hflat, haddr2, _⟩ :=
    cstrFlatBytes_split_getElem (transparentArgvStrBase inputs) 0 inputs.argv h0
  have hget : (transparentArgvAddrs inputs)[0]'(by rw [length_transparentArgvAddrs]; exact h0) =
      transparentArgvStrBase inputs + BitVec.ofNat 64 pre.length := by
    unfold transparentArgvAddrs; simp only [packCStringList_eq, Nat.zero_add] at haddr2 ⊢; exact haddr2
  have hbase := transparentArgvAddrs_zero h0
  have htot_le : (cstrFlatBytes inputs.argv).length ≤ 2 ^ 64 := by
    have h1 := transparentInfoBytes_len_le hv
    rw [hsplit1, List.length_append, List.length_append] at h1; omega
  have hc := Entails.trans hblk (ptsTo_mid (transparentArgvStrBase inputs) .discarded hflat htot_le)
  rw [← hget, hbase] at hc
  have hhead : inputs.argv.head? = some s0 := by
    cases h : inputs.argv with
    | nil => simp [h] at h0
    | cons _ _ => simp [s0, h]
  have hnz := hbase ▸ transparentArgvAddr_ne_zero hv h0
  have hpure : inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ transparentArgvStrBase inputs ≠ 0#64 :=
    ⟨hhead, argv_no_nul hv h0, hnz⟩
  exact Entails.trans hc (Entails.trans (pure_sepConj_intro_left hpure Entails.rfl)
    (sepExists_intro
      (fun s => ⌜inputs.argv.head? = some s ∧ 0#8 ∉ s ∧ transparentArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (transparentArgvStrBase inputs) .discarded (s ++ [0#8])) s0))

end LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
