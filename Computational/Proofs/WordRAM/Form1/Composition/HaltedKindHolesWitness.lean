/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`X25519Pt` codec, `SessionGroupAndKemOK`, `realPEParams` in exported signatures)
public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import (`modelRAMTime`, `modelRAMTimeByKind`, `modelWireMin` in exported signatures)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import (`realUnreachedPrims` in exported signatures)
public import Computational.Specifications.LibsignalCli.ElfNative
-- proof-setup: allow-public-import (`cwfPrimitives.kemKeyGen` in exported signatures)
public import Computational.Proofs.SignalPqxdh.CwfPrimitives
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Regime A / Regime B witnesses for the premises of `hKindHoles`

Untrusted, proofs only. `HolesPremises` lists, in order, every antecedent of `hKindHoles` in
`HeadlineClose.compiledHaltedKindForNative_of_holes_modelAdvKLink` (`hLaw`, `hPtW`,
`SetupFits32 S`, `CryptoWellFormedPrimitivesδ P`, `SpqrOutBounded P`,
`SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh`, `hqs`, `hWin : RAMWordWindow w`,
`modelWireMin ≤ n`, and `RAMWidthOK w (2 * (modelRAMTime … + modelRAMTimeByKind …)) nIO`).

The witnesses inhabit them at `Pt := X25519Pt` (codec `instBitCodecX25519PtAbstract`), the real
primitive bundle `holesP := modelPrims (realUnreachedPrims holesKemKeyGen) realPEParams` (with the
non-vacuity Kyber-1024-shaped key generator `cwfPrimitives.kemKeyGen`), the real session group /
KEM `(realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT, x25519DecT,
x25519Delta)`, and the `HaltedKind66Witness` parameters (`S = ⟨4, …⟩`, `b = ⟨16, 16, 16, 16⟩`,
`qep = 2`, `qStart = 2`, `qs = fun _ => 4`):
* `holes_regimeA_w64` (`w = 64`, `n = 2 ^ 20`, `ℓ = 1`);
* `holes_regimeB_w192_n130` (`w = 192`, `n = 2 ^ 130`, `ℓ = 1`);
* `holes_regimeB_w192_n130_lmax` (`w = 192`, `n = 2 ^ 130`, `ℓ = 999999`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes modelPrims realUnreachedPrims)
open CryptoVerification.E2E.Abstract (SessionGroupAndKemOK sessionIOBound)
open CryptoVerification.E2E.RAM (modelRAMTime modelRAMTimeByKind modelWireMin)

/-- Every antecedent of `hKindHoles` (`HeadlineClose.compiledHaltedKindForNative_of_holes_modelAdvKLink`),
in order, at fixed `(Pt, S, ℓ, P, C, K, qep, decT, encT, Dh, encPt, δ_dh, b, qStart, qs, w, n)`. -/
def HolesPremises (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto)
    (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) : Prop :=
  LawfulBitCodec Pt ∧
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) ∧
  SetupFits32 S ∧
  CryptoWellFormedPrimitivesδ P ∧
  SpqrOutBounded P ∧
  SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh ∧
  (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) ∧
  RAMWordWindow w ∧
  modelWireMin ≤ n ∧
  RAMWidthOK w
    (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
    (sessionIOBound ℓ qep n)

/-! ## 1. Regime-independent premises -/

/-- `instBitCodecX25519PtAbstract` is lawful. -/
theorem holes_lawful : LawfulBitCodec X25519Pt :=
  Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_bitCodecPt x25519EncT x25519DecT
    Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_publicKey
    Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519DecT_x25519EncT

/-- `X25519Pt` points encode in exactly `256 ≤ 512` bits. -/
theorem holes_ptW : ∃ k ≤ 512, ∀ p : X25519Pt, (BitCodec.encode p).length = k :=
  ⟨256, by decide, fun p => Computational.Proofs.WordRAM.Compile.MacroWordAtomic.pk_len
    (x25519EncT p)⟩

/-- Concrete Kyber-1024-shaped key generator (`cwfPrimitives.kemKeyGen`:
`seed ↦ (fitBytes 1568 (seed.take 32), fitBytes 3168 seed)`). -/
abbrev holesKemKeyGen : List UInt8 → List UInt8 × List UInt8 :=
  SpecTests.SignalPqxdh.cwfPrimitives.kemKeyGen

/-- Concrete primitive bundle: the real unreached primitives at `holesKemKeyGen`. -/
noncomputable abbrev holesP : Primitives :=
  modelPrims (realUnreachedPrims holesKemKeyGen) realPEParams

/-- `CryptoWellFormedPrimitivesδ holesP`. -/
theorem holes_cwf : CryptoWellFormedPrimitivesδ holesP :=
  Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cryptoWellFormedPrimitivesδ_realUnreachedPrims
    holesKemKeyGen
    (fun seed => ⟨SpecTests.SignalPqxdh.fitBytes_length 1568 (seed.take 32),
      SpecTests.SignalPqxdh.fitBytes_length 3168 seed⟩)
    (fun targetPk => SignalPqxdh.prob_le_one_div_two_pow_of_toReal
      (SpecTests.SignalPqxdh.cwfPrimitives_kem_coll_bound targetPk))

/-- `SpqrOutBounded holesP`. -/
theorem holes_spqr : SpqrOutBounded holesP :=
  Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.modelPrims_spqrOutBounded _ _

/-- Concrete `SessionGroupAndKemOK` at `(realPEParams, x25519Dh, x25519Delta)` under `ℓ < 10 ^ 6`. -/
theorem holes_sess {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) :
    SessionGroupAndKemOK ℓ realPEParams.C realPEParams.Q.K x25519Dh x25519EncPt x25519EncT
      x25519DecT x25519Delta where
  encaps1_total := fun hdr rand h =>
    (Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses.encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl).1 hdr rand h
  sym_roundtrip := LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aes256Dec_aes256Enc
  plain_bound := hℓ
  dh_commutes := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_commutes
  x25519_realizes := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519RealizesDh_realCrypto
  dec_enc := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519DecT_x25519EncT
  enc_ne_dummy := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519EncT_ne_dummyKey
  dh_zero := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_zero
  dh_ker_uniform := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_kerUniform
  dh_base_coll := Computational.Proofs.LibsignalCli.ConcreteX25519Group.x25519Dh_base_fiber_prob_le

/-! ## 2. Regime A / Regime B -/

/-- The `HaltedKind66Witness` setup `S = ⟨4, 4, 4, 4, 4, 4⟩`. -/
abbrev holesS : Setup := ⟨4, 4, 4, 4, 4, 4⟩

/-- The `HaltedKind66Witness` budget `b = ⟨16, 16, 16, 16⟩`. -/
abbrev holesB : QueryBudget := ⟨16, 16, 16, 16⟩

/-- Generic assembly from the regime-specific `RAMWidthOK`. -/
theorem holesPremises_of {ℓ w n : ℕ} (hℓ : ℓ < 10 ^ 6) (hWin : RAMWordWindow w)
    (hn : modelWireMin ≤ n)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime holesS ℓ 2 holesB 2 (fun _ => 4) (sessionIOBound ℓ 2 n) +
        modelRAMTimeByKind holesS ℓ 2 holesB 2 (fun _ => 4) (sessionIOBound ℓ 2 n)))
      (sessionIOBound ℓ 2 n)) :
    HolesPremises X25519Pt holesS ℓ holesP realPEParams.C realPEParams.Q.K 2 x25519DecT
      x25519EncT x25519Dh x25519EncPt x25519Delta holesB 2 (fun _ => 4) w n :=
  ⟨holes_lawful, holes_ptW, by unfold SetupFits32; decide, holes_cwf, holes_spqr, holes_sess hℓ,
    fun _ _ => show 2 * (4 + 1) + 25002 < 2 ^ 32 by decide, hWin, hn, hW⟩

/-- **Regime A (`w = 64`, `n = 2 ^ 20`, `ℓ = 1`)**: every `hKindHoles` premise is inhabited. -/
theorem holes_regimeA_w64 :
    HolesPremises X25519Pt holesS 1 holesP realPEParams.C realPEParams.Q.K 2 x25519DecT
      x25519EncT x25519Dh x25519EncPt x25519Delta holesB 2 (fun _ => 4) 64 (2 ^ 20) :=
  holesPremises_of (by decide) ⟨by decide, by decide⟩ (by unfold modelWireMin; decide)
    (by unfold RAMWidthOK; decide)

/-- **Regime B (`w = 192`, `n = 2 ^ 130`, `ℓ = 1`)**: every `hKindHoles` premise is inhabited. -/
theorem holes_regimeB_w192_n130 :
    HolesPremises X25519Pt holesS 1 holesP realPEParams.C realPEParams.Q.K 2 x25519DecT
      x25519EncT x25519Dh x25519EncPt x25519Delta holesB 2 (fun _ => 4) 192 (2 ^ 130) :=
  holesPremises_of (by decide) ⟨by decide, by decide⟩ (by unfold modelWireMin; decide)
    (by unfold RAMWidthOK; decide)

/-- **Regime B at the largest admissible `ℓ = 999999`** (`w = 192`, `n = 2 ^ 130`). -/
theorem holes_regimeB_w192_n130_lmax :
    HolesPremises X25519Pt holesS 999999 holesP realPEParams.C realPEParams.Q.K 2 x25519DecT
      x25519EncT x25519Dh x25519EncPt x25519Delta holesB 2 (fun _ => 4) 192 (2 ^ 130) :=
  holesPremises_of (by decide) ⟨by decide, by decide⟩ (by unfold modelWireMin; decide)
    (by unfold RAMWidthOK; decide)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHolesWitness
