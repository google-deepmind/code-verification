/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Semantics
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Specifications.SignalSession.CliProcess

/-!
# Whole-Process `Program.pureMem` ELF Runner and 6-Target `SampleNTT` Excuse (`CliElfRun`)

**Trusted: definitions used by the statement.** Split out of `CliBinaryPq.lean` so directory-opaque security headlines
(`Symbolic/Specifications/Refinement/ElfBindingKeygen.lean`,
`Computational/Specifications/LibsignalCli/HeadlineKeygenAbstract.lean`) can bind to `cliRun elf`,
`realPEParams`, `realPEParamsWithKeygen`, and the 6-entry `SampleNTT` divergence excuse
(`MlKemSampleNttStuckAt`, `CliReachesSampleNttStuck`, `OutcomeOrExcusedAbort`) **without**
transitively importing `PqDir.lean`, `PqDirNoMatch.lean`, `SmDir.lean`, `RecordCodecs/Proto.lean`,
or `CliElf.lean`.

Parametric in `elf : ElfImage` (never imports `CliElf.lean`, preserving `CliElfLib` isolation under
`scripts/check_lib_roots.py` L4).
-/

set_option autoImplicit false

public section

namespace CryptoVerification.SignalSession

open Arm64 (Program State Steps)
open Arm64.Process (ElfImage ProcessRunsTo)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.E2E (
  PEParams PEParamsWithKeygen PqxdhPrims u8Vec vecU8
)

/-! ## Closed cryptographic primitives executed by the linked `libsignal-cli` ELF -/

/-- Closed `Crypto` primitives executed by the linked `libsignal-cli` ELF: FIPS 180-4 SHA-256
compression, FIPS 197 AES-256, and RFC 7748 X25519. -/
@[expose] def realCrypto : Crypto where
  F := CryptoVerification.LibsignalSpqrV1.sha256Compress
  E := CryptoGames.AES256.aes256Enc
  D := CryptoGames.AES256.aes256Dec
  X := CryptoGames.RFC7748.x25519Ref
  pubKey := CryptoGames.RFC7748.x25519PubFromSecretRef

/-- Closed `PqxdhPrims` primitives executed by the linked `libsignal-cli` ELF: FIPS 180-4 SHA-512
compression, `libcrux` Kyber-1024 (round 3), and FIPS 203 ML-KEM-768 incremental. -/
@[expose] noncomputable def realPqxdhPrims : PqxdhPrims where
  F512 := CryptoGames.SHA512.sha512CompressState
  encaps := CryptoGames.MLKEM.kyber1024EncapsVec
  decaps := CryptoGames.MLKEM.kyber1024DecapsVec
  K := CryptoGames.MLKEM.mlkem768Incremental

/-- Closed `PEParams` primitive bundle (`⟨realCrypto, realPqxdhPrims⟩`) executed by the linked
`libsignal-cli` ELF. -/
@[expose] noncomputable def realPEParams : PEParams := ⟨realCrypto, realPqxdhPrims⟩

/-- Closed `PEParamsWithKeygen` bundle including all 5 newly binary-reached `keygen` primitives
(`sigPkGen`, `realXeddsaSign`, `realScalarMul`, `realScalarAdd`, `kyber1024KemKeyGen`). -/
@[expose] noncomputable def realPEParamsWithKeygen : PEParamsWithKeygen where
  base := realPEParams
  sigPkGen := fun a =>
    vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar (u8Vec 32 a)))
  sigSign := CryptoGames.XEdDSA.realXeddsaSign
  scalarMul := CryptoGames.XEdDSA.realScalarMul
  scalarAdd := CryptoGames.XEdDSA.realScalarAdd
  kemKeyGen := CryptoGames.MLKEM.kyber1024KemKeyGen

/-! ## `Program.pureMem` ELF runner -/

/-- Whole-process execution of `elf` on `i` under hook-free, unpatched `Program.pureMem` semantics
producing CLI outcome `o`. -/
@[expose] def CliRunsTo (elf : ElfImage) (i : Inputs) (o : Outcome) : Prop :=
  ∃ s0, elf.loadState (cliProcessInputs i) = .ok s0 ∧
    _root_.Arm64.Process.ProcessRunsTo Program.pureMem s0 (OutcomeMatchesProcess o)

open Classical in
/-- Whole-process `CliRun` induced by `CliRunsTo elf`. -/
@[expose] noncomputable def cliRun (elf : ElfImage) : CliRun := fun i =>
  if h : ∃ o, CliRunsTo elf i o then some (Classical.choose h) else none

/-! ## 5-target legacy + 6-target keygen `SampleNTT` seed-divergence excuses (`DEV-CLI22`) -/

/-- Mangled `.symtab` symbol of the 6th `SampleNTT` entry point
(`libcrux_ml_kem::mlkem1024::kyber::generate_key_pair`, AAPCS64 `x0 = seed64`, `x8 = sret`). -/
@[expose] def kyber1024KeyGenSym : String :=
  "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair"

/-- The 5 `libcrux_ml_kem` entry points reached by `init`/`send`/`recv` that run `SampleNTT`
(`sample_from_xof`): Kyber-1024 `encapsulate` / `decapsulate` and incremental ML-KEM-768
`from_seed` / `encapsulate1` / `decapsulate_compressed_key`. At entry `u` (resolved uniquely in
`elf.symbols` via `Obj.lookupUnique`, failing closed to `False` if missing or non-unique; AAPCS64
`x0`, and `x1` for `encapsulate1`'s length), `MlKemSampleNttStuckAt elf u` says the call's
`SHAKE-128` matrix seed never yields 256 coefficients `< 3329`, i.e. the real loop cannot finish. -/
@[expose] def MlKemSampleNttStuckAt (elf : ElfImage) (u : State) : Prop :=
  (Arm64.Obj.lookupUnique "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulate" elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Kyber1024EncapsTerminates (u.mem.readBytes (u.readReg64 .x0) 1568)) ∨
  (Arm64.Obj.lookupUnique "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates (u.mem.readBytes (u.readReg64 .x0) 3168)) ∨
  (Arm64.Obj.lookupUnique "_RNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes9from_seed" elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Mlkem768FromSeedTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 64, by
          generalize 64 = n; generalize u.readReg64 .x0 = b
          induction n generalizing b with | zero => rfl | succ _ ih => exact congrArg Nat.succ (ih _)⟩) ∨
  (Arm64.Obj.lookupUnique "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate1" elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Mlkem768Encaps1Terminates
        (u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat)) ∨
  (Arm64.Obj.lookupUnique "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental26decapsulate_compressed_key" elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Mlkem768DecapsTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 2400, by
          generalize 2400 = n; generalize u.readReg64 .x0 = b
          induction n generalizing b with | zero => rfl | succ _ ih => exact congrArg Nat.succ (ih _)⟩)

/-- Run on `i` under `Program.pureMem` reaches a running state at one of the 5 `init`/`send`/`recv`
`SampleNTT` entry points whose seed never terminates (DEV-CLI22). -/
@[expose] def CliReachesSampleNttStuck (elf : ElfImage) (i : Inputs) : Prop :=
  ∃ s0 u, elf.loadState (cliProcessInputs i) = .ok s0 ∧
    Steps Program.pureMem s0 u ∧
    u.status = .Running ∧ MlKemSampleNttStuckAt elf u

/-- The 6 `libcrux_ml_kem` entry points across `keygen`/`init`/`send`/`recv`: the 5 session targets
(`MlKemSampleNttStuckAt`) plus Kyber-1024 `generate_key_pair` (`kyber1024KeyGenSym`,
`Kyber1024KeyGenTerminates`). -/
@[expose] def MlKemSampleNttStuckAtKeygen (elf : ElfImage) (u : State) : Prop :=
  MlKemSampleNttStuckAt elf u ∨
  (Arm64.Obj.lookupUnique kyber1024KeyGenSym elf.symbols = some u.pc ∧
    ¬ CryptoGames.MLKEM.Kyber1024KeyGenTerminates
        ⟨u.mem.readBytes (u.readReg64 .x0) 64, by
          generalize 64 = n; generalize u.readReg64 .x0 = b
          induction n generalizing b with | zero => rfl | succ _ ih => exact congrArg Nat.succ (ih _)⟩)

/-- Run on `i` under `Program.pureMem` reaches a running state at one of the 6
`keygen`/`init`/`send`/`recv` `SampleNTT` entry points whose seed never terminates (DEV-CLI22). -/
@[expose] def CliReachesSampleNttStuckKeygen (elf : ElfImage) (i : Inputs) : Prop :=
  ∃ s0 u, elf.loadState (cliProcessInputs i) = .ok s0 ∧
    Steps Program.pureMem s0 u ∧
    u.status = .Running ∧ MlKemSampleNttStuckAtKeygen elf u

/-- Any 5-target `MlKemSampleNttStuckAt` witness lifts to the 6-target `MlKemSampleNttStuckAtKeygen`. -/
theorem mlKemSampleNttStuckAt_imp_keygen {elf : ElfImage} {u : State}
    (h : MlKemSampleNttStuckAt elf u) : MlKemSampleNttStuckAtKeygen elf u :=
  Or.inl h

/-- Any 5-target `CliReachesSampleNttStuck` witness lifts to the 6-target `CliReachesSampleNttStuckKeygen`. -/
theorem cliReachesSampleNttStuck_imp_keygen {elf : ElfImage} {i : Inputs}
    (h : CliReachesSampleNttStuck elf i) : CliReachesSampleNttStuckKeygen elf i := by
  rcases h with ⟨s0, u, hload, hsteps, hrun, hstuck⟩
  exact ⟨s0, u, hload, hsteps, hrun, Or.inl hstuck⟩

/-- **The outcome of `run` on `i` meets `P`, or `run` has no outcome on an excused input**
(DEV-CLI22): either `run i = some o` with `P o`, or `run i = none` and `exc i`. -/
@[expose] def OutcomeOrExcusedAbort (exc : Inputs → Prop) (run : CliRun) (i : Inputs)
    (P : Outcome → Prop) : Prop :=
  (∃ o, run i = some o ∧ P o) ∨ (run i = none ∧ exc i)

end CryptoVerification.SignalSession
