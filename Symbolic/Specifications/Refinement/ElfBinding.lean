/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import LibsignalBinary.Specifications.SignalSession.CliRun
public import Symbolic.Specifications.Refinement.Statement

/-!
# Whole-Process ELF Binding for Directory-Opaque `keygen` Refinement

**Trusted: the statement.**

Binds `Statement` to the unpatched `Program.pureMem` ARM64 ELF runner (`cliRun elf` from
`CliElfRun.lean`), the 6-target `SampleNTT` divergence excuse (`CliReachesSampleNttStuck`), and
the fully closed 11-field `OpaqueSymbolSemantics` `realOpaqueSem interp` fixing:
- the 7 SPQR V1 operations to `LibsignalSpqrV1` at `(realCrypto.F, realPqxdhPrims.K)`;
- `vk` to `pubBytes interp`;
- `kemPk` to `(CryptoGames.MLKEM.kyber1024KeyPair ·).1`;
- `kemDecap` (keyed by 64-byte seed, `Concretization.lean:178`) to `realPqxdhPrims.decaps` on
  `(CryptoGames.MLKEM.kyber1024KeyPair seed).2`;
- `sign` (swapping Symbolic `(sk, nonce, msg)` into `realXeddsaSign (sk, msg, nonce)`) to
  `CryptoGames.XEdDSA.realXeddsaSign`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Keygen

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (OpaqueSymbolSemantics pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (ValidCliAddress)
open DY.Libsignal.Refinement (
  sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol
  aesCbcEncryptSymbol aesCbcDecryptSymbol
)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open CryptoVerification.SignalSession (
  Address CliHooks CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen Inputs Outcome cliRun
  realCrypto realPqxdhPrims
)

/-- Agreement between `CliHooks` `W` and `ExternInterpretation` `interp` on the seven primitives
evaluated through `interp` by `gamma`. -/
@[expose] def HooksMatchInterpretationKg (interp : ExternInterpretation) (W : CliHooks) : Prop :=
  W.C.F = sha256CompressFunction interp ∧
  (∀ p k iv : ByteString, k.length = 32 → iv.length = 16 →
    interp aesCbcEncryptSymbol [p, k, iv] =
      some (CryptoGames.LibsignalSession.aesCbcEncrypt W.C.E (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) p)) ∧
  (∀ c k iv : ByteString, k.length = 32 → iv.length = 16 →
    interp aesCbcDecryptSymbol [c, k, iv] =
      CryptoGames.LibsignalSession.aesCbcDecrypt W.C.D (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) c) ∧
  (∀ a b : List.Vector (BitVec 8) 32,
    interp x25519AgreementSymbol [a.toList, b.toList] = some (W.C.X a b).toList) ∧
  (∀ a : List.Vector (BitVec 8) 32,
    interp x25519PublicKeySymbol [a.toList] = some (W.C.pubKey a).toList) ∧
  (∀ (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32),
    interp kyberEncapsSymbol [pk.toList, rand.toList] =
      some ((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList)) ∧
  (∀ (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568),
    interp kyberDecapsSymbol [sk.toList, ct.toList] = some (W.Q.decaps sk ct).toList)

/-- Closed CLI primitive bundle executed by the linked ELF (`realCrypto`, `realPqxdhPrims`). -/
@[expose] noncomputable def realCliHooksKg : CliHooks := ⟨realCrypto, realPqxdhPrims⟩

/-- Extern interpretation `interp` agrees with the closed primitives executed by the linked ELF. -/
@[expose] def RealPrimsMatchKg (interp : ExternInterpretation) : Prop :=
  HooksMatchInterpretationKg interp realCliHooksKg

/-! ## Closed 11-Field `OpaqueSymbolSemantics` (`realOpaqueSem`, Zero Existential `T`) -/

@[expose] def spqrDirOfParamsKg? (p : HwBytes) : Option CryptoVerification.LibsignalSpqrV1.Direction :=
  if p = [0#8] then some .a2b
  else if p = [1#8] then some .b2a
  else none

@[expose] def spqrIdxOfBytesKg? (idxBytes : HwBytes) : Option (BitVec 32) :=
  match idxBytes with
  | [b0, b1, b2, b3] =>
      some (BitVec.ofNat 32
        (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24)))
  | _ => none

@[expose] noncomputable def realSpqrInitKg (k p : HwBytes) : HwBytes :=
  match spqrDirOfParamsKg? p with
  | some dir =>
      match CryptoVerification.LibsignalSpqrV1.initialState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
        { direction := dir
          version := .v1
          minVersion := .v1
          authKey := k
          chainParams := CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS } with
      | .ok st => st
      | .error _ => []
  | none => []

@[expose] def realSpqrChainKeyKg (k p idxBytes : HwBytes) : HwBytes :=
  match spqrDirOfParamsKg? p, spqrIdxOfBytesKg? idxBytes with
  | some dir, some idx =>
      match CryptoVerification.LibsignalSpqrV1.Chain.new
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) k dir.switch
        CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS.intoPb with
      | .ok chain0 =>
          match chain0.recvKey
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) 0#64 idx with
          | .ok (_, key) => key
          | .error _ => []
      | .error _ => []
  | _, _ => []

@[expose] noncomputable def realSpqrSendStateKg (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (st', _, _) => st'
  | none => []

@[expose] noncomputable def realSpqrSendKeyKg (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, some v, _) => v.toList
  | _ => []

@[expose] noncomputable def realSpqrSendMsgKg (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, _, msg) => msg
  | none => []

@[expose] noncomputable def realSpqrRecvStateKg (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (st', _) => st'
  | .error _ => []

@[expose] noncomputable def realSpqrRecvKeyKg (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (_, some k) => k
  | _ => []

/-- Closed Round-3 CRYSTALS-Kyber-1024 public key from a 64-byte seed (`1568` bytes). -/
@[expose] noncomputable def realKemPk (seed : HwBytes) : HwBytes :=
  (CryptoGames.MLKEM.kyber1024KeyPair seed).1

/-- Closed Round-3 CRYSTALS-Kyber-1024 decapsulation keyed by 64-byte seed (`Concretization.lean:178`
passes `s.bytes : seed64` to `S.kemDecap`): checks `ct.length = 1568`, derives the 3168-byte secret
key via `kyber1024KeyPair`, and evaluates `realPqxdhPrims.decaps` (returning `List.replicate 32 0#8`
on wrong-length ciphertexts rather than silently truncating via `toByteVec` or returning `[]`,
avoiding `concat dh3 [] = dh3` collisions). -/
@[expose] noncomputable def realKemDecap (seed ct : HwBytes) : HwBytes :=
  if ct.length = 1568 then
    (realPqxdhPrims.decaps
      (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2)
      (CryptoGames.MLKEM.toByteVec 1568 ct)).toList
  else
    List.replicate 32 0#8

/-- Closed XEdDSA signing in Symbolic `(sk, nonce, msg)` argument order: swaps `(nonce, msg)` into
`CryptoGames.XEdDSA.realXeddsaSign (sk, msg, rand64)` (matching `curve25519.rs:66-117`). -/
@[expose] def realXeddsaSignSym (sk nonce msg : HwBytes) : HwBytes :=
  (CryptoGames.XEdDSA.realXeddsaSign
    (sk.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec) (nonce.map UInt8.ofBitVec)).map
    UInt8.toBitVec

/-- Fully closed `OpaqueSymbolSemantics` pinning all 11 fields to the real SPQR V1, X25519,
Round-3 Kyber-1024, and XEdDSA implementations (zero existential `SetupSymbolSemantics`). -/
@[expose] noncomputable def realOpaqueSem (interp : ExternInterpretation) :
    OpaqueSymbolSemantics where
  init := realSpqrInitKg
  chainKey := realSpqrChainKeyKg
  sendState := realSpqrSendStateKg
  sendKey := realSpqrSendKeyKg
  sendMsg := realSpqrSendMsgKg
  recvState := realSpqrRecvStateKg
  recvKey := realSpqrRecvKeyKg
  kemPk := realKemPk
  kemDecap := realKemDecap
  vk := pubBytes interp
  sign := realXeddsaSignSym

end DY.Libsignal.Composed.Refinement.Keygen

namespace DY.Libsignal.Composed.Refinement.Cli

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open CryptoVerification.SignalSession (
  Address Inputs Outcome cliRun CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
)
open Arm64.Process (ElfImage)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliReachableKeygen CliTurnKg CompRefinesCliKeygen ExternContractsHoldKeygen
  InputsForKg KeygenBoot KeygenInputsFor KeygenSetup KeygenSetupWF RealPrimsMatchKg
  ValidCallKeygen keygenCoinsLen realOpaqueSem runFnToRelationKg
)

/-! ## Progress and Whole-Process Directory-Opaque Refinement -/

/-- Admissibility of the real ELF primitives under the symbolic extern contracts. -/
@[expose] def RealPrimsAdmissible : Prop :=
  ∃ interp : ExternInterpretation, ExternContractsHoldKeygen interp ∧ RealPrimsMatchKg interp

/-- Hook-free `Program.pureMem` ELF run relation (`cliRun elf`). -/
@[expose] def elfRel (elf : ElfImage) : Inputs → Option Outcome → Prop :=
  runFnToRelationKg (cliRun elf)

/-- Progress up to `SampleNTT` seed divergence (`CliReachesSampleNttStuckKeygen` on `keygen`
covering all 6 targets including `kyber1024KeyGenSym`, and `CliReachesSampleNttStuck` on post-boot
`init` / `send` / `recv`, DEV-CLI22):
1. Initial `keygen <me> <n>` from `emptyDir` (`ValidCliAddress me`, `n ≤ 100`, `452 + 352 * n` B
   coins): exits `0` with empty `stdout`, or reaches 6-target `SampleNTT` divergence;
2. Every post-boot guarded `init` / `send` / `recv` call at any turn reachable from
   `KeygenBoot.initDirs`: halts with an outcome, or reaches 5-target `SampleNTT` divergence. -/
@[expose] def CliElfProgress (elf : ElfImage) : Prop :=
  (∀ (me : Address) (n : Nat) (coins : HwBytes) (i : Inputs),
    ValidCliAddress me → n ≤ 100 → coins.length = keygenCoinsLen n →
    KeygenInputsFor me n coins i →
    (∃ d, cliRun elf i = some (.exited 0 [] d)) ∨ CliReachesSampleNttStuckKeygen elf i) ∧
  (∀ interp : ExternInterpretation, ExternContractsHoldKeygen interp → RealPrimsMatchKg interp →
    ∀ ks : KeygenSetup, KeygenSetupWF ks →
    ∀ kb : KeygenBoot (elfRel elf) ks,
    ∀ t : CliTurnKg,
      CliReachableKeygen (elfRel elf) ks kb.rawDirB (CliTurnKg.init kb.initDirs) t →
    ∀ (c : CliCallKg) (i : Inputs),
      ValidCallKeygen ks kb.rawDirB t c → InputsForKg c (t.dirs c.party) i →
      cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i)

/-- Directory-opaque CLI trace refinement over run relation `R` starting from `emptyDirs` +
`KeygenBoot` + `pinPeerIdentity` with closed `realOpaqueSem` (zero existential `T`). -/
@[expose] def CompRefinesCliFor (R : Inputs → Option Outcome → Prop) : Prop :=
  CompRefinesCliKeygen RealPrimsMatchKg CryptoGames.MLKEM.kyber1024KeyPair realOpaqueSem R

/-- Whole-process directory-opaque trace refinement and progress for ELF image `bytes` starting
from `emptyDirs` through `keygen` → `pinPeerIdentity` → `init` / `send` / `recv` with closed
`realOpaqueSem` (zero `RecordCodecs/Proto.lean`, zero `PqDir.lean`, zero `∃ T`). -/
@[expose] def CompRefinesCliBinary (bytes : List (BitVec 8)) : Prop :=
  RealPrimsAdmissible ∧
  ∃ elf : ElfImage,
    ElfImage.parse bytes = .ok elf ∧
    CliElfProgress elf ∧
    CompRefinesCliFor (elfRel elf)

end DY.Libsignal.Composed.Refinement.Cli

namespace DY.Libsignal.Composed.Refinement.Keygen

/-- Compatibility alias for `Cli.RealPrimsAdmissible`. -/
abbrev RealPrimsAdmissibleKg : Prop :=
  DY.Libsignal.Composed.Refinement.Cli.RealPrimsAdmissible

/-- Compatibility alias for `Cli.elfRel`. -/
abbrev elfRelKg (elf : Arm64.Process.ElfImage) :
    CryptoVerification.SignalSession.Inputs →
      Option CryptoVerification.SignalSession.Outcome → Prop :=
  DY.Libsignal.Composed.Refinement.Cli.elfRel elf

/-- Compatibility alias for `Cli.CliElfProgress`. -/
abbrev CliElfProgressKeygen (elf : Arm64.Process.ElfImage) : Prop :=
  DY.Libsignal.Composed.Refinement.Cli.CliElfProgress elf

/-- Compatibility alias for `Cli.CompRefinesCliFor`. -/
abbrev CompRefinesCliKeygenFor
    (R : CryptoVerification.SignalSession.Inputs →
      Option CryptoVerification.SignalSession.Outcome → Prop) : Prop :=
  DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliFor R

/-- Compatibility alias for `Cli.CompRefinesCliBinary`. -/
abbrev CompRefinesCliKeygenBinary (bytes : List (BitVec 8)) : Prop :=
  DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliBinary bytes

end DY.Libsignal.Composed.Refinement.Keygen
