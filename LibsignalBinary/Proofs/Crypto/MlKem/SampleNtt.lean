/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import

/-!
# `SampleNTT` Excuse & Termination Bifurcation (`LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt`)

Connects the 5 `SampleNTT` (`sample_from_xof`) entry points of `libcrux_ml_kem` in
`GeneratedLean.CryptoAtoms` to the top-level ELF specification predicates
`MlKemSampleNttStuckAt`, `CliReachesSampleNttStuck`, and `OutcomeOrExcusedAbort` in
`LibsignalBinary.Specifications.SignalSession.CliBinaryPq` (`LibsignalBinary`):

1. **Non-`SampleNTT` entry points (unconditionally total `AbiCallOk`)**:
   - `KeyPairCompressedBytes::{pk1, pk2}` (`KeyPairSlice.lean`),
   - `mlkem768::incremental::validate_pk_bytes` (`Incremental768.lean`),
   - `mlkem768::incremental::encapsulate2` (`Incremental768.lean`),
   - `EncapsState<3, SIMD128Vector>::to_bytes` (`PolyNeon.lean`),
   - `constant_time_ops::*` (`ConstantTimeSelect.lean`, `ConstantTimeOps.lean`),
   - `PortableVector::deserialize_{4, 5, 11}` (`PortableDeserializeBase.lean`, `PortableDeserialize.lean`).

2. **The 5 `SampleNTT` entry points (AAPCS64 `x8` indirect result, first input pointer in `x0`)**:
   - `mlkem1024::kyber::encapsulate`: `x0 = pk_ptr` (`1568`B) -> `Kyber1024EncapsTerminates`,
   - `mlkem1024::kyber::decapsulate`: `x0 = sk_ptr` (`3168`B) -> `Kyber1024DecapsTerminates`,
   - `KeyPairCompressedBytes::from_seed`: `x0 = seed_ptr` (`64`B) -> `Mlkem768FromSeedTerminates`,
   - `mlkem768::incremental::encapsulate1`: `x0 = hdr_ptr`, `x1 = hdr_len` ->
     `Mlkem768Encaps1Terminates` (`hdr_len < 64 ∨ Shake128MatrixTerminates (hdr.take 32) 3`),
   - `mlkem768::incremental::decapsulate_compressed_key`: `x0 = dk_ptr` (`2400`B) ->
     `Mlkem768DecapsTerminates`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt

open Arm64 (State Program Steps)
open Arm64.Process (ElfImage)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates
  Kyber1024DecapsTerminates
  Kyber1024KeyGenTerminates
  Mlkem768FromSeedTerminates
  Mlkem768Encaps1Terminates
  Mlkem768DecapsTerminates
  Shake128MatrixTerminates
)
open CryptoVerification.SignalSession (
  Inputs
  Outcome
  CliRun
  CliRunsTo
  cliRun
  cliProcessInputs
  MlKemSampleNttStuckAt
  MlKemSampleNttStuckAtKeygen
  CliReachesSampleNttStuck
  CliReachesSampleNttStuckKeygen
  OutcomeOrExcusedAbort
)
open LibsignalBinary.Proofs.Crypto.Spec (
  CryptoSampleNttPlacement
  CryptoSampleNttSymtab
  kyberEncapsSym
  kyberDecapsSym
  kyberKeyGenSym
  mlkemFromSeedSym
  mlkemEncaps1Sym
  mlkemDecapsSym
)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom
)

/-! ## 1. Short-Header Totality on `mlkem768::incremental::encapsulate1` -/

/-- When `hdr.length < 64` (`x1 <= 0x3f`), `Mlkem768Encaps1Terminates hdr` holds unconditionally,
    matching the binary's 5-instruction early `Err(InvalidInputLength)` return before `SampleNTT`. -/
theorem mlkem768Encaps1Terminates_of_lt64 {hdr : List (BitVec 8)} (h : hdr.length < 64) :
    Mlkem768Encaps1Terminates hdr :=
  Or.inl h

/-- On valid-length headers (`64 ≤ hdr.length`), `Mlkem768Encaps1Terminates hdr` reduces to
    `Shake128MatrixTerminates (hdr.take 32) 3`. -/
theorem mlkem768Encaps1Terminates_iff_matrix_of_ge64 {hdr : List (BitVec 8)}
    (h : 64 ≤ hdr.length) :
    Mlkem768Encaps1Terminates hdr ↔ Shake128MatrixTerminates (hdr.take 32) 3 := by
  unfold Mlkem768Encaps1Terminates
  constructor
  · rintro (hlt | hmat)
    · omega
    · exact hmat
  · exact Or.inr

/-! ## 2. Entry-State `MlKemSampleNttStuckAt` Introduction via `CryptoSampleNttSymtab` -/

theorem readBytes_len (m : Arm64.Memory) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

/-- At `kyber::encapsulate` entry (`u.pc = pl.symAddr kyberEncapsSym`), a non-terminating `1568`-byte
    public key in `x0` satisfies `MlKemSampleNttStuckAt elf u`. -/
theorem stuckAt_kyber_encaps {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr kyberEncapsSym)
    (hdiv : ¬ Kyber1024EncapsTerminates (u.mem.readBytes (u.readReg64 .x0) 1568)) :
    MlKemSampleNttStuckAt elf u := by
  left
  exact ⟨hpc ▸ hsym.lookup_kyber_encaps, hdiv⟩

/-- Atom-address corollary for `kyber::encapsulate` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_kyber_encaps_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom.id)
    (hdiv : ¬ Kyber1024EncapsTerminates (u.mem.readBytes (u.readReg64 .x0) 1568)) :
    MlKemSampleNttStuckAt elf u :=
  stuckAt_kyber_encaps hsym (hpc.trans hpl.sym_kyber_encaps.symm) hdiv

/-- At `kyber::decapsulate` entry (`u.pc = pl.symAddr kyberDecapsSym`), a non-terminating `3168`-byte
    secret key in `x0` satisfies `MlKemSampleNttStuckAt elf u`. -/
theorem stuckAt_kyber_decaps {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr kyberDecapsSym)
    (hdiv : ¬ Kyber1024DecapsTerminates (u.mem.readBytes (u.readReg64 .x0) 3168)) :
    MlKemSampleNttStuckAt elf u := by
  right; left
  exact ⟨hpc ▸ hsym.lookup_kyber_decaps, hdiv⟩

/-- Atom-address corollary for `kyber::decapsulate` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_kyber_decaps_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom.id)
    (hdiv : ¬ Kyber1024DecapsTerminates (u.mem.readBytes (u.readReg64 .x0) 3168)) :
    MlKemSampleNttStuckAt elf u :=
  stuckAt_kyber_decaps hsym (hpc.trans hpl.sym_kyber_decaps.symm) hdiv

/-- At `KeyPairCompressedBytes::from_seed` entry (`u.pc = pl.symAddr mlkemFromSeedSym`), a
    non-terminating `64`-byte seed in `x0` satisfies `MlKemSampleNttStuckAt elf u`. -/
theorem stuckAt_mlkem_from_seed {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr mlkemFromSeedSym)
    (hdiv : ¬ Mlkem768FromSeedTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len u.mem (u.readReg64 .x0) 64⟩) :
    MlKemSampleNttStuckAt elf u := by
  right; right; left
  exact ⟨hpc ▸ hsym.lookup_mlkem_from_seed, hdiv⟩

/-- Atom-address corollary for `KeyPairCompressedBytes::from_seed` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_mlkem_from_seed_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seedAtom.id)
    (hdiv : ¬ Mlkem768FromSeedTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len u.mem (u.readReg64 .x0) 64⟩) :
    MlKemSampleNttStuckAt elf u :=
  stuckAt_mlkem_from_seed hsym (hpc.trans hpl.sym_mlkem_from_seed.symm) hdiv

/-- At `mlkem768::incremental::encapsulate1` entry (`u.pc = pl.symAddr mlkemEncaps1Sym`), a
    non-terminating `(x0, x1)` header slice (`64 ≤ x1.toNat`) satisfies `MlKemSampleNttStuckAt elf u`. -/
theorem stuckAt_mlkem_encaps1 {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr mlkemEncaps1Sym)
    (hdiv : ¬ Mlkem768Encaps1Terminates (u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat)) :
    MlKemSampleNttStuckAt elf u := by
  right; right; right; left
  exact ⟨hpc ▸ hsym.lookup_mlkem_encaps1, hdiv⟩

/-- Atom-address corollary for `mlkem768::incremental::encapsulate1` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_mlkem_encaps1_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1Atom.id)
    (hdiv : ¬ Mlkem768Encaps1Terminates (u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat)) :
    MlKemSampleNttStuckAt elf u :=
  stuckAt_mlkem_encaps1 hsym (hpc.trans hpl.sym_mlkem_encaps1.symm) hdiv

/-- At `mlkem768::incremental::decapsulate_compressed_key` entry (`u.pc = pl.symAddr mlkemDecapsSym`),
    a non-terminating `2400`-byte decapsulation key in `x0` satisfies `MlKemSampleNttStuckAt elf u`. -/
theorem stuckAt_mlkem_decaps {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr mlkemDecapsSym)
    (hdiv : ¬ Mlkem768DecapsTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len u.mem (u.readReg64 .x0) 2400⟩) :
    MlKemSampleNttStuckAt elf u := by
  right; right; right; right
  exact ⟨hpc ▸ hsym.lookup_mlkem_decaps, hdiv⟩

/-- Atom-address corollary for `mlkem768::incremental::decapsulate_compressed_key` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_mlkem_decaps_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_keyAtom.id)
    (hdiv : ¬ Mlkem768DecapsTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len u.mem (u.readReg64 .x0) 2400⟩) :
    MlKemSampleNttStuckAt elf u :=
  stuckAt_mlkem_decaps hsym (hpc.trans hpl.sym_mlkem_decaps.symm) hdiv

/-- At `mlkem1024::kyber::generate_key_pair` entry (`u.pc = pl.symAddr kyberKeyGenSym`),
    a non-terminating `64`-byte seed in `x0` satisfies `MlKemSampleNttStuckAtKeygen elf u`. -/
theorem stuckAt_kyber_keygen {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.symAddr kyberKeyGenSym)
    (hdiv : ¬ Kyber1024KeyGenTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len u.mem (u.readReg64 .x0) 64⟩) :
    MlKemSampleNttStuckAtKeygen elf u :=
  Or.inr ⟨hpc ▸ hsym.lookup_kyber_keygen, hdiv⟩

/-- Atom-address corollary for `mlkem1024::kyber::generate_key_pair` via `CryptoSampleNttPlacement`. -/
theorem stuckAt_kyber_keygen_atom {elf : ElfImage} {pl : LinkPlacement} {u : State}
    (hpl : CryptoSampleNttPlacement pl)
    (hsym : CryptoSampleNttSymtab elf pl)
    (hpc : u.pc = pl.atomAddr rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pairAtom.id)
    (hdiv : ¬ Kyber1024KeyGenTerminates
      ⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len u.mem (u.readReg64 .x0) 64⟩) :
    MlKemSampleNttStuckAtKeygen elf u :=
  stuckAt_kyber_keygen hsym (hpc.trans hpl.sym_kyber_keygen.symm) hdiv

/-! ## 3. Whole-Process `CliReachesSampleNttStuck` & `OutcomeOrExcusedAbort` Bifurcation -/

/-- Reaching any running state `u` satisfying `MlKemSampleNttStuckAt elf u` from `elf.loadState`
    establishes `CliReachesSampleNttStuck elf i`. -/
theorem cliReachesSampleNttStuck_of_steps {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 u : State}
    (hvalid : cpu.Valid)
    (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hsteps : Steps Program.pureMem s0 u)
    (hrun : u.status = .Running)
    (hstuck : MlKemSampleNttStuckAt elf u) :
    CliReachesSampleNttStuck elf i :=
  ⟨cpu, hvalid, hauxv, s0, u, hload, hsteps, hrun, hstuck⟩

/-- Reaching any running state `u` satisfying `MlKemSampleNttStuckAtKeygen elf u` from
    `elf.loadState` establishes `CliReachesSampleNttStuckKeygen elf i`. -/
theorem cliReachesSampleNttStuckKeygen_of_steps {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 u : State}
    (hvalid : cpu.Valid)
    (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hsteps : Steps Program.pureMem s0 u)
    (hrun : u.status = .Running)
    (hstuck : MlKemSampleNttStuckAtKeygen elf u) :
    CliReachesSampleNttStuckKeygen elf i :=
  ⟨cpu, hvalid, hauxv, s0, u, hload, hsteps, hrun, hstuck⟩

/-- When no `Outcome` is reached by `CliRunsTo elf i`, `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_no_runsTo {elf : ElfImage} {i : Inputs}
    (hno : ∀ o, ¬ CliRunsTo elf i o) :
    cliRun elf i = none := by
  unfold cliRun
  split_ifs with h
  · rcases h with ⟨o, ho⟩; exact False.elim (hno o ho)
  · rfl

set_option linter.deprecated false in
/-- Terminating branch of `OutcomeOrExcusedAbort`: if `CliRunsTo elf i o` holds and is unique,
    `P o` implies `OutcomeOrExcusedAbort exc (cliRun elf) i P`. -/
theorem outcomeOrExcusedAbort_of_runsTo {exc : Inputs → Prop} {elf : ElfImage}
    {i : Inputs} {o : Outcome} {P : Outcome → Prop}
    (hruns : CliRunsTo elf i o)
    (huniq : ∀ o', CliRunsTo elf i o' → o' = o)
    (hP : P o) :
    OutcomeOrExcusedAbort exc (cliRun elf) i P := by
  left
  have hex : ∃ o', CliRunsTo elf i o' := ⟨o, hruns⟩
  refine ⟨Classical.choose hex, ?_, ?_⟩
  · unfold cliRun
    rw [dif_pos hex]
  · rw [huniq _ (Classical.choose_spec hex)]; exact hP

/-- Excused `SampleNTT` divergence branch of `OutcomeOrExcusedAbort`: when `CliRunsTo elf i` has no
    terminating outcome and `CliReachesSampleNttStuck elf i` holds, `OutcomeOrExcusedAbort` holds. -/
theorem outcomeOrExcusedAbort_of_sampleNttStuck {elf : ElfImage} {i : Inputs}
    {P : Outcome → Prop}
    (hno : ∀ o, ¬ CliRunsTo elf i o)
    (hstuck : CliReachesSampleNttStuck elf i) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P :=
  Or.inr ⟨cliRun_eq_none_of_no_runsTo hno, hstuck⟩

/-- 6-target keygen counterpart of `outcomeOrExcusedAbort_of_sampleNttStuck`. -/
theorem outcomeOrExcusedAbort_of_sampleNttStuckKeygen {elf : ElfImage} {i : Inputs}
    {P : Outcome → Prop}
    (hno : ∀ o, ¬ CliRunsTo elf i o)
    (hstuck : CliReachesSampleNttStuckKeygen elf i) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i P :=
  Or.inr ⟨cliRun_eq_none_of_no_runsTo hno, hstuck⟩

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNtt
