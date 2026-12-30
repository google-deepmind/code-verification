/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.Spec
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Placement-Level `SampleNTT` Divergence Seam (`Crypto.MlKem.SampleNttDivBase`)

Shared placement-level definitions for the 6 `libcrux_ml_kem` `SampleNTT` rejection-sampling
entry points (`SampleNttStuckAtPl`, `SampleNttDivergesAtPl`, `SampleNttStuckPost`,
`SampleNttExcuseCtx`) bridged via `AtomSep.stopAllowed` (`ProofLib.Logic.Core`) in
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase

open Arm64
open Arm64.Process (ElfImage IsSingleThreadMonOf MtState MtSteps ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails ExecAt Reaches
  stopAllowed pers pers_mono pers_elim
  sepExists_intro sepExists_elim sepForall_intro sepForall_elim
  sepImp_intro sepImp_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates Kyber1024KeyGenTerminates
  Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates Mlkem768DecapsTerminates
)
open CryptoVerification.SignalSession (MlKemSampleNttStuckAt MlKemSampleNttStuckAtKeygen)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttSymtab
  kyberEncapsSym kyberDecapsSym kyberKeyGenSym mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym
)

theorem readBytes_len_eq (m : Memory) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

/-- Placement-level counterpart of `MlKemSampleNttStuckAt`: machine state `u` is at one of the
5 `init`/`send`/`recv` `libcrux_ml_kem` `SampleNTT` entry points (`pl.symAddr`) whose input seed
never terminates. -/
@[expose] def SampleNttStuckAtPl (pl : LinkPlacement) (u : State) : Prop :=
  (u.pc = pl.symAddr kyberEncapsSym ∧
    ¬ Kyber1024EncapsTerminates (u.mem.readBytes (u.readReg64 .x0) 1568)) ∨
  (u.pc = pl.symAddr kyberDecapsSym ∧
    ¬ Kyber1024DecapsTerminates (u.mem.readBytes (u.readReg64 .x0) 3168)) ∨
  (u.pc = pl.symAddr mlkemFromSeedSym ∧
    ¬ Mlkem768FromSeedTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩) ∨
  (u.pc = pl.symAddr mlkemEncaps1Sym ∧
    ¬ Mlkem768Encaps1Terminates
        (u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat)) ∨
  (u.pc = pl.symAddr mlkemDecapsSym ∧
    ¬ Mlkem768DecapsTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len_eq u.mem (u.readReg64 .x0) 2400⟩)

/-- Placement-level `SampleNttStuckAtPl pl u` implies `MlKemSampleNttStuckAt elf u` once `.symtab`
matches `pl.symAddr` on the 5 session `SampleNTT` symbols. -/
theorem sampleNttStuckAtPl_to_elf {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl) (hst : SampleNttStuckAtPl pl u) :
    MlKemSampleNttStuckAt elf u := by
  unfold MlKemSampleNttStuckAt
  rcases hst with ⟨hpc, hn⟩ | ⟨hpc, hn⟩ | ⟨hpc, hn⟩ | ⟨hpc, hn⟩ | ⟨hpc, hn⟩
  · exact Or.inl ⟨hpc ▸ hsym.lookup_kyber_encaps, hn⟩
  · exact Or.inr (Or.inl ⟨hpc ▸ hsym.lookup_kyber_decaps, hn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hpc ▸ hsym.lookup_mlkem_from_seed, hn⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc ▸ hsym.lookup_mlkem_encaps1, hn⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc ▸ hsym.lookup_mlkem_decaps, hn⟩)))

/-- 6-target placement-level counterpart of `MlKemSampleNttStuckAtKeygen`: `SampleNttStuckAtPl` or
Kyber-1024 `generate_key_pair` (`kyberKeyGenSym`) on a non-terminating 64-byte seed. -/
@[expose] def SampleNttStuckAtPlKeygen (pl : LinkPlacement) (u : State) : Prop :=
  SampleNttStuckAtPl pl u ∨
  (u.pc = pl.symAddr kyberKeyGenSym ∧
    ¬ Kyber1024KeyGenTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩)

/-- Placement-level `SampleNttStuckAtPlKeygen pl u` implies `MlKemSampleNttStuckAtKeygen elf u`
once `.symtab` matches `pl.symAddr` on all 6 `SampleNTT` symbols. -/
theorem sampleNttStuckAtPlKeygen_to_elf {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl) (hst : SampleNttStuckAtPlKeygen pl u) :
    MlKemSampleNttStuckAtKeygen elf u := by
  rcases hst with h5 | ⟨hpc, hn⟩
  · exact Or.inl (sampleNttStuckAtPl_to_elf hsym h5)
  · exact Or.inr ⟨hpc ▸ hsym.lookup_kyber_keygen, hn⟩

/-- Machine state `u` is `.Running`, satisfies `SampleNttStuckAtPl pl u`, AND diverges in
multi-threaded `Program.pureMem` execution from any single-threaded state `mu` corresponding to `u`. -/
@[expose] def SampleNttDivergesAtPl (pl : LinkPlacement) (u : State) : Prop :=
  u.status = .Running ∧
  SampleNttStuckAtPl pl u ∧
  ∀ (mu : MtState) (mon : Bool), IsSingleThreadMonOf mu u mon →
    ∀ msf : MtState, MtSteps Program.pureMem mu msf → msf.procStatus = .Running

/-- Postcondition assertion packaging live resources `P_entry` at `pc'` together with a continuation
from `AtomSep.stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry` to `ExecAt onExit pc'`. -/
@[expose] def SampleNttStuckPost (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ P_entry : SepProp,
    ⌜∀ onExit : ProcessOutcome → Prop,
      (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ⊢ ExecAt onExit pc'⌝ ∗
    P_entry

/-- Absorb any spatial `Frame` into `SampleNttStuckPost pl pc'`. -/
theorem sampleNttStuckPost_absorb (pl : LinkPlacement) (pc' : BitVec 64) (Frame : SepProp) :
    (SampleNttStuckPost pl pc' ∗ Frame) ⊢ SampleNttStuckPost pl pc' := by
  unfold SampleNttStuckPost
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun P_entry => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hexec => ?_
  refine Entails.trans ?_
    (sepExists_intro
      (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit pc'⌝ ∗ Q)
      (P_entry ∗ Frame))
  refine pure_sepConj_intro_left (fun onExit => ?_) Entails.rfl
  exact Entails.trans (by sep_perm : (stopAllowed (SampleNttDivergesAtPl pl) ∗ (P_entry ∗ Frame)) ⊢
    (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ∗ Frame)
    (ExecAt.frame_drop Frame (hexec onExit))

/-- Persistent continuation token allowing any `Reaches` proof to discharge a `¬ *Terminates`
branch upon establishing `SampleNttStuckPost pl pc`. -/
@[expose] def SampleNttExcuseCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  pers (∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtx onExit pl) := by
  unfold SampleNttExcuseCtx; infer_instance

/-- `AtomSep.stopAllowed (SampleNttDivergesAtPl pl)` entails `SampleNttExcuseCtx onExit pl`. -/
theorem stopAllowed_entails_sampleNttExcuseCtx (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    stopAllowed (SampleNttDivergesAtPl pl) ⊢ SampleNttExcuseCtx onExit pl := by
  unfold SampleNttExcuseCtx
  refine Entails.trans SepPersistent.persistent (pers_mono ?_)
  refine sepForall_intro fun pc' => sepImp_intro ?_
  unfold SampleNttStuckPost
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun P_entry => ?_
  have hperm :
      (stopAllowed (SampleNttDivergesAtPl pl) ∗
        (⌜∀ onExit', (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ⊢ ExecAt onExit' pc'⌝ ∗ P_entry)) ⊢
      ⌜∀ onExit', (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) ⊢ ExecAt onExit' pc'⌝ ∗
        (stopAllowed (SampleNttDivergesAtPl pl) ∗ P_entry) := by
    sep_perm
  exact Entails.trans hperm (pure_sepConj_elim_left fun hexec => hexec onExit)

/-- Discharges `Reaches onExit pc P post` for arbitrary `post` whenever `P` splits into
`SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc ∗ R`. -/
theorem reaches_of_sampleNttStuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtx onExit pl ∗ SampleNttStuckPost pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtx
  exact sepImp_elim
    (Entails.trans (pers_elim _)
      (sepForall_elim (fun pc' => SampleNttStuckPost pl pc' -∗ ExecAt onExit pc') pc))

/-! ## 6-Target `keygen` Divergence Seam (`SampleNttDivergesAtPlKeygen`) -/

/-- 6-target counterpart of `SampleNttDivergesAtPl` covering `kyber::generate_key_pair`. -/
@[expose] def SampleNttDivergesAtPlKeygen (pl : LinkPlacement) (u : State) : Prop :=
  u.status = .Running ∧
  SampleNttStuckAtPlKeygen pl u ∧
  ∀ (mu : MtState) (mon : Bool), IsSingleThreadMonOf mu u mon →
    ∀ msf : MtState, MtSteps Program.pureMem mu msf → msf.procStatus = .Running

/-- 6-target counterpart of `SampleNttStuckPost`. -/
@[expose] def SampleNttStuckPostKeygen (pl : LinkPlacement) (pc' : BitVec 64) : SepProp :=
  ∃ₛ P_entry : SepProp,
    ⌜∀ onExit : ProcessOutcome → Prop,
      (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ P_entry) ⊢ ExecAt onExit pc'⌝ ∗
    P_entry

/-- Absorb any spatial `Frame` into `SampleNttStuckPostKeygen pl pc'`. -/
theorem sampleNttStuckPostKeygen_absorb (pl : LinkPlacement) (pc' : BitVec 64) (Frame : SepProp) :
    (SampleNttStuckPostKeygen pl pc' ∗ Frame) ⊢ SampleNttStuckPostKeygen pl pc' := by
  unfold SampleNttStuckPostKeygen
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun P_entry => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hexec => ?_
  refine Entails.trans ?_
    (sepExists_intro
      (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ Q) ⊢ ExecAt onExit pc'⌝ ∗ Q)
      (P_entry ∗ Frame))
  refine pure_sepConj_intro_left (fun onExit => ?_) Entails.rfl
  exact Entails.trans (by sep_perm : (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ (P_entry ∗ Frame)) ⊢
    (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ P_entry) ∗ Frame)
    (ExecAt.frame_drop Frame (hexec onExit))

/-- Persistent continuation token allowing `keygen` `Reaches` proofs to discharge a
`¬ Kyber1024KeyGenTerminates` branch upon establishing `SampleNttStuckPostKeygen pl pc`. -/
@[expose] def SampleNttExcuseCtxKeygen (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    SepProp :=
  pers (∀ₛ pc', SampleNttStuckPostKeygen pl pc' -∗ ExecAt onExit pc')

instance instSepPersistentSampleNttExcuseCtxKeygen (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) : SepPersistent (SampleNttExcuseCtxKeygen onExit pl) := by
  unfold SampleNttExcuseCtxKeygen; infer_instance

/-- `AtomSep.stopAllowed (SampleNttDivergesAtPlKeygen pl)` entails `SampleNttExcuseCtxKeygen onExit pl`. -/
theorem stopAllowed_entails_sampleNttExcuseCtxKeygen (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    stopAllowed (SampleNttDivergesAtPlKeygen pl) ⊢ SampleNttExcuseCtxKeygen onExit pl := by
  unfold SampleNttExcuseCtxKeygen
  refine Entails.trans SepPersistent.persistent (pers_mono ?_)
  refine sepForall_intro fun pc' => sepImp_intro ?_
  unfold SampleNttStuckPostKeygen
  rw [AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun P_entry => ?_
  have hperm :
      (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗
        (⌜∀ onExit', (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ P_entry) ⊢ ExecAt onExit' pc'⌝ ∗ P_entry)) ⊢
      ⌜∀ onExit', (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ P_entry) ⊢ ExecAt onExit' pc'⌝ ∗
        (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ P_entry) := by
    sep_perm
  exact Entails.trans hperm (pure_sepConj_elim_left fun hexec => hexec onExit)

/-- Discharges `Reaches onExit pc P post` whenever `P` splits into
`SampleNttExcuseCtxKeygen onExit pl ∗ SampleNttStuckPostKeygen pl pc ∗ R`. -/
theorem reaches_of_sampleNttStuckKeygen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ (SampleNttExcuseCtxKeygen onExit pl ∗ SampleNttStuckPostKeygen pl pc) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.of_execAt post (Entails.trans hsplit (ExecAt.frame_drop R ?_))
  unfold SampleNttExcuseCtxKeygen
  exact sepImp_elim
    (Entails.trans (pers_elim _)
      (sepForall_elim (fun pc' => SampleNttStuckPostKeygen pl pc' -∗ ExecAt onExit pc') pc))

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase
