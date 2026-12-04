/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Definitions and Unfolding Equations for `KeygenSpecBridge.TermProj`

Defines the term-level projection `projTerm` from `keygen` traces (`setupTraceN ks`, `nA = 0`,
`nB ∈ {0, 1}`) to legacy traces (`setupTrace r0` + `padNetSteps`), its left inverse `unprojTerm`,
the projected ghost `projGhost`, and the structural safety invariants (`SafeTerm`, `FillKnows`,
`EncapEntropyKnown`) together with their exact `DY.Bytes.rec` unfolding equations.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics gamma litOf pubBytes randTerm)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOtKyberNonce
   keygenOtKyberSeed keygenSpkNonce keygenSpkSec realKemDecap realKemPk realOpaqueSem
   realXeddsaSignSym)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem patchInterpForKeygen realKemPk_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (tagTerm termDepth zeroPad zeroTree)

/-! ## 1. Primitive Length Lemmas (`realXeddsaSignSym`, `realKemDecap`) -/

theorem realXeddsaSignSym_length (sk nonce msg : HwBytes) :
    (realXeddsaSignSym sk nonce msg).length = 64 := by
  simp only [realXeddsaSignSym, CryptoGames.XEdDSA.realXeddsaSign,
    CryptoGames.XEdDSA.realXeddsaPrims, CryptoGames.XEdDSA.realXeddsaPrimsBase,
    CryptoGames.XEdDSA.realScalarAdd, VerifiedLibraries.Common.encodeEd,
    VerifiedLibraries.Common.natToLeBytes, List.length_map, List.length_append,
    List.length_take, List.length_range, List.length_singleton]
  decide

theorem realKemDecap_length (seed ct : HwBytes) (hct : ct.length = 1568) :
    (realKemDecap seed ct).length = 32 := by
  simp only [realKemDecap, hct, ↓reduceIte]
  exact List.Vector.toList_length _

/-! ## 2. Projection Configuration `ProjCfg` -/

/-- Bundles the parameters of the `keygen → legacy` term projection. -/
structure ProjCfg where
  interp : ExternInterpretation
  ks : KeygenSetup
  w : PQXDHSpqrSetup
  gN : Ghost
  M : Nat

namespace ProjCfg

@[expose] def baseA (cfg : ProjCfg) : Nat :=
  if cfg.w.withOpk then 32 else 22

@[expose] noncomputable def interp' (cfg : ProjCfg) : ExternInterpretation :=
  patchInterpForKeygen cfg.interp cfg.w (keygenLrKyberSeed cfg.ks.coinsB)

@[expose] noncomputable def S0 (cfg : ProjCfg) : OpaqueSymbolSemantics :=
  bridgeSem cfg.interp cfg.ks

@[expose] noncomputable def SN (cfg : ProjCfg) : OpaqueSymbolSemantics :=
  realOpaqueSem cfg.interp

@[expose] def extraPubSpkA (cfg : ProjCfg) : DY.Bytes :=
  DY.DiffieHellman.dhPk (randTerm cfg.baseA 32)

@[expose] def extraSigSpkA (cfg : ProjCfg) : DY.Bytes :=
  DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 1) 64)
    (DY.Libsignal.PQXDH.encodeEC cfg.extraPubSpkA)

@[expose] def extraPubPqA (cfg : ProjCfg) : DY.Bytes :=
  DY.PQKem.kemPk (randTerm (cfg.baseA + 6) 64)

@[expose] def extraSigPqA (cfg : ProjCfg) : DY.Bytes :=
  DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 7) 64)
    (DY.Libsignal.PQXDH.encodeKEM cfg.extraPubPqA)

@[expose] def extraPubOtB : DY.Bytes :=
  DY.PQKem.kemPk (randTerm 26 64)

@[expose] def extraSigOtB : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 27 64)
    (DY.Libsignal.PQXDH.encodeKEM extraPubOtB)

@[expose] def vSpkA (cfg : ProjCfg) : HwBytes :=
  pubBytes cfg.interp (keygenSpkSec cfg.ks.coinsA)

@[expose] def vSigSpkA (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsA) (keygenSpkNonce cfg.ks.coinsA)
    (DY.Libsignal.Composed.Refinement.ecKey cfg.vSpkA)

@[expose] noncomputable def vPqA (cfg : ProjCfg) : HwBytes :=
  realKemPk (keygenLrKyberSeed cfg.ks.coinsA)

@[expose] noncomputable def vSigPqA (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsA) (keygenLrKyberNonce cfg.ks.coinsA)
    (DY.Libsignal.Composed.Refinement.kyberKey cfg.vPqA)

@[expose] noncomputable def vOtB (cfg : ProjCfg) : HwBytes :=
  realKemPk (keygenOtKyberSeed cfg.ks.coinsB 0)

@[expose] noncomputable def vSigOtB (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsB) (keygenOtKyberNonce cfg.ks.coinsB 0)
    (DY.Libsignal.Composed.Refinement.kyberKey cfg.vOtB)

@[expose] def setupPayload (k : Nat) : DY.Bytes :=
  DY.Concat.concat (litOf []) (zeroPad k)

@[expose] def fillPayload (t : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad 1) (zeroTree t)

@[expose] def tSpkA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 0) cfg.vSpkA

@[expose] def tSigSpkA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 1) cfg.vSigSpkA

@[expose] noncomputable def tPqA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 2) cfg.vPqA

@[expose] noncomputable def tSigPqA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 3) cfg.vSigPqA

@[expose] noncomputable def tOtB (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 4) cfg.vOtB

@[expose] noncomputable def tSigOtB (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 5) cfg.vSigOtB

@[expose] def bobSpkSigTerm : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
    (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))

@[expose] def bobLrPqSigTerm : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
    (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))

end ProjCfg

/-! ## 3. Structural Safety Invariant `SafeTerm` -/

open ProjCfg

private def safeRand (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.Random.Random Prop :=
  fun x _ =>
    x.pack ≠ randTerm 11 64 ∧
    x.pack ≠ randTerm 16 64 ∧
    x.pack ≠ randTerm 17 64 ∧
    x.pack ≠ randTerm cfg.baseA 32 ∧
    x.pack ≠ randTerm (cfg.baseA + 1) 64 ∧
    x.pack ≠ randTerm (cfg.baseA + 6) 64 ∧
    x.pack ≠ randTerm (cfg.baseA + 7) 64 ∧
    (cfg.w.withOpk = true → x.pack ≠ randTerm 26 64 ∧ x.pack ≠ randTerm 27 64)

private def safeLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Prop :=
  fun _ _ => True

private def safeConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x rec => rec x.lhs ∧ rec x.rhs

private def safeDhPk (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Prop :=
  fun x rec => x.sk = randTerm cfg.baseA 32 ∨ rec x.sk

private def safeDh (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Prop :=
  fun x rec =>
    (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧
    ((x.sk = randTerm cfg.baseA 32 ∧
        ∃ s, x.pk = DY.DiffieHellman.dhPk s ∧ rec x.pk ∧ s ≠ randTerm cfg.baseA 32) ∨
     (rec x.pk ∧ rec x.sk))

private def safeKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Prop :=
  fun x rec => rec x.salt ∧ rec x.ikm

private def safeSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x rec => rec x.key ∧ rec x.iv ∧ rec x.msg

private def safeTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Prop :=
  fun x rec => rec x.input

private def safeVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x rec => rec x.key

private def safeKemPk (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Prop :=
  fun x rec =>
    x.sk = randTerm 16 64 ∨
    x.sk = randTerm (cfg.baseA + 6) 64 ∨
    (cfg.w.withOpk = true ∧ x.sk = randTerm 26 64) ∨
    rec x.sk

private def safeKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x rec => rec x.pk ∧ rec x.entropy

private def safeKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Prop :=
  fun x rec => rec x.pk ∧ rec x.entropy

private def safeKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Prop :=
  fun x rec => (x.sk = randTerm 16 64 ∨ rec x.sk) ∧ rec x.cipher

private def safeVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Prop :=
  fun x rec => rec x.sk

private def safeSign (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Prop :=
  fun x rec =>
    x.pack = cfg.extraSigSpkA ∨
    x.pack = cfg.extraSigPqA ∨
    (cfg.w.withOpk = true ∧ x.pack = extraSigOtB) ∨
    x.pack = bobSpkSigTerm ∨
    x.pack = bobLrPqSigTerm ∨
    (x.sk ≠ randTerm 5 32 ∧ rec x.sk ∧ rec x.nonce ∧ rec x.msg)

private def safeSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params
private def safeSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def safeSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def safeSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def safeSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def safeSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def safeSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params ∧ rec x.idx
private def safeTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x rec => rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private abbrev safeLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop
  | 0 => safeLit
private abbrev safeConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop
  | 0 => safeConcat
private abbrev safeDhFuns (cfg : ProjCfg) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop
  | 0 => safeDhPk cfg
  | 1 => safeDh cfg
private abbrev safeKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop
  | 0 => safeKdf
private abbrev safeSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop
  | 0 => safeSym
private abbrev safeTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop
  | 0 => safeTrunc
private abbrev safeVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop
  | 0 => safeVar
private abbrev safeKemFuns (cfg : ProjCfg) : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => safeKemPk cfg
  | 1 => safeKemEncap
  | 2 => safeKemSS
  | 3 => safeKemRej
private abbrev safeSigFuns (cfg : ProjCfg) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop
  | 0 => safeVk
  | 1 => safeSign cfg
private abbrev safeSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => safeSpqrInit
  | 1 => safeSpqrSendSt
  | 2 => safeSpqrSendKey
  | 3 => safeSpqrSendMsg
  | 4 => safeSpqrRecvSt
  | 5 => safeSpqrRecvKey
  | 6 => safeSpqrChainKey
private abbrev safeTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop
  | 0 => safeTrWire

private abbrev safeAllFuns (cfg : ProjCfg) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => safeRand cfg
  | 1 => DY.Bytes.PartialFunction.combine safeLitFuns
  | 2 => DY.Bytes.PartialFunction.combine safeConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (safeDhFuns cfg)
  | 4 => DY.Bytes.PartialFunction.combine safeKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine safeSymFuns
  | 6 => DY.Bytes.PartialFunction.combine safeTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine safeVarFuns
  | 8 => DY.Bytes.PartialFunction.combine (safeKemFuns cfg)
  | 9 => DY.Bytes.PartialFunction.combine (safeSigFuns cfg)
  | 10 => DY.Bytes.PartialFunction.combine safeSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine safeTrWireFuns

private abbrev safeFn (cfg : ProjCfg) : DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (safeAllFuns cfg)

/-- Trace-independent structural safety invariant on `keygen` terms: normalized `Dh`, Bob's
`randTerm 11/16/17` and extra setup randoms only in their canonical setup/protocol positions,
and `RejKey` only with `randTerm 16 64`. -/
def SafeTerm (cfg : ProjCfg) (t : DY.Bytes) : Prop := t.rec (safeFn cfg)

section SafeUnfold
unseal DY.Bytes

private theorem rec_eq_safeFn (cfg : ProjCfg) {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (safeFn cfg) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [safeFn, safeAllFuns, safeLitFuns, safeConcatFuns, safeDhFuns,
        safeKdfFuns, safeSymFuns, safeTruncFuns, safeVarFuns, safeKemFuns, safeSigFuns,
        safeSpqrFuns, safeTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    SafeTerm cfg (DY.BytesView.pack x) = pf x (fun y _ => SafeTerm cfg y) := by
  unfold SafeTerm
  rw [@DY.Bytes.rec_eq _ F _ _ Prop pf (safeFn cfg) hsub x]

theorem safeTerm_rand (cfg : ProjCfg) (x : DY.Random.Random DY.Bytes) :
    SafeTerm cfg x.pack ↔
      x.pack ≠ randTerm 11 64 ∧ x.pack ≠ randTerm 16 64 ∧ x.pack ≠ randTerm 17 64 ∧
      x.pack ≠ randTerm cfg.baseA 32 ∧ x.pack ≠ randTerm (cfg.baseA + 1) 64 ∧
      x.pack ≠ randTerm (cfg.baseA + 6) 64 ∧ x.pack ≠ randTerm (cfg.baseA + 7) 64 ∧
      (cfg.w.withOpk = true → x.pack ≠ randTerm 26 64 ∧ x.pack ≠ randTerm 27 64) := by
  rw [rec_eq_safeFn cfg (safeRand cfg) x]; rfl

theorem safeTerm_lit (cfg : ProjCfg) (x : DY.Literal.Literal.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ True := by
  rw [rec_eq_safeFn cfg safeLit x]; rfl

theorem safeTerm_concat (cfg : ProjCfg) (l r : DY.Bytes) :
    SafeTerm cfg (DY.Concat.concat l r) ↔ SafeTerm cfg l ∧ SafeTerm cfg r := by
  change SafeTerm cfg ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg safeConcat]; rfl

theorem safeTerm_dhPk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.DiffieHellman.dhPk s) ↔ s = randTerm cfg.baseA 32 ∨ SafeTerm cfg s := by
  change SafeTerm cfg ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg (safeDhPk cfg)]; rfl

theorem safeTerm_dh_pack (cfg : ProjCfg) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔
      (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧
      ((x.sk = randTerm cfg.baseA 32 ∧
          ∃ s, x.pk = DY.DiffieHellman.dhPk s ∧ SafeTerm cfg x.pk ∧ s ≠ randTerm cfg.baseA 32) ∨
       (SafeTerm cfg x.pk ∧ SafeTerm cfg x.sk)) := by
  rw [rec_eq_safeFn cfg (safeDh cfg) x]; rfl

theorem safeTerm_kdf (cfg : ProjCfg) (s i : DY.Bytes) :
    SafeTerm cfg (DY.KdfExtract.kdfExtract s i) ↔ SafeTerm cfg s ∧ SafeTerm cfg i := by
  change SafeTerm cfg ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg safeKdf]; rfl

theorem safeTerm_sym (cfg : ProjCfg) (k i m : DY.Bytes) :
    SafeTerm cfg (DY.SymEnc.symEnc k i m) ↔ SafeTerm cfg k ∧ SafeTerm cfg i ∧ SafeTerm cfg m := by
  change SafeTerm cfg ({ key := k, iv := i, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg safeSym]; rfl

theorem safeTerm_trunc (cfg : ProjCfg) (a : DY.Bytes) :
    SafeTerm cfg (DY.Trunc.trunc8 a) ↔ SafeTerm cfg a := by
  change SafeTerm cfg ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg safeTrunc]; rfl

theorem safeTerm_var (cfg : ProjCfg) (x : DY.X25519.Variant.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.key := by
  rw [rec_eq_safeFn cfg safeVar x]; rfl

theorem safeTerm_kemPk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.PQKem.kemPk s) ↔
      s = randTerm 16 64 ∨ s = randTerm (cfg.baseA + 6) 64 ∨
      (cfg.w.withOpk = true ∧ s = randTerm 26 64) ∨ SafeTerm cfg s := by
  change SafeTerm cfg ({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg (safeKemPk cfg)]; rfl

theorem safeTerm_kemEncap (cfg : ProjCfg) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.pk ∧ SafeTerm cfg x.entropy := by
  rw [rec_eq_safeFn cfg safeKemEncap x]; rfl

theorem safeTerm_kemSS (cfg : ProjCfg) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.pk ∧ SafeTerm cfg x.entropy := by
  rw [rec_eq_safeFn cfg safeKemSS x]; rfl

theorem safeTerm_kemRej (cfg : ProjCfg) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ (x.sk = randTerm 16 64 ∨ SafeTerm cfg x.sk) ∧ SafeTerm cfg x.cipher := by
  rw [rec_eq_safeFn cfg safeKemRej x]; rfl

theorem safeTerm_vk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.Signature.vk s) ↔ SafeTerm cfg s := by
  change SafeTerm cfg ({ sk := s } : DY.Signature.Vk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_safeFn cfg safeVk]; rfl

theorem safeTerm_sign (cfg : ProjCfg) (x : DY.Signature.Sign.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔
      x.pack = cfg.extraSigSpkA ∨ x.pack = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ x.pack = extraSigOtB) ∨
      x.pack = bobSpkSigTerm ∨ x.pack = bobLrPqSigTerm ∨
      (x.sk ≠ randTerm 5 32 ∧ SafeTerm cfg x.sk ∧ SafeTerm cfg x.nonce ∧ SafeTerm cfg x.msg) := by
  rw [rec_eq_safeFn cfg (safeSign cfg) x]; rfl

theorem safeTerm_spqrInit (cfg : ProjCfg) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.authKey ∧ SafeTerm cfg x.params := by
  rw [rec_eq_safeFn cfg safeSpqrInit x]; rfl

theorem safeTerm_spqrSendSt (cfg : ProjCfg) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.st ∧ SafeTerm cfg x.coins := by
  rw [rec_eq_safeFn cfg safeSpqrSendSt x]; rfl

theorem safeTerm_spqrSendKey (cfg : ProjCfg) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.st ∧ SafeTerm cfg x.coins := by
  rw [rec_eq_safeFn cfg safeSpqrSendKey x]; rfl

theorem safeTerm_spqrSendMsg (cfg : ProjCfg) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.st ∧ SafeTerm cfg x.coins := by
  rw [rec_eq_safeFn cfg safeSpqrSendMsg x]; rfl

theorem safeTerm_spqrRecvSt (cfg : ProjCfg) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.st ∧ SafeTerm cfg x.msg := by
  rw [rec_eq_safeFn cfg safeSpqrRecvSt x]; rfl

theorem safeTerm_spqrRecvKey (cfg : ProjCfg) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.st ∧ SafeTerm cfg x.msg := by
  rw [rec_eq_safeFn cfg safeSpqrRecvKey x]; rfl

theorem safeTerm_spqrChainKey (cfg : ProjCfg) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.authKey ∧ SafeTerm cfg x.params ∧ SafeTerm cfg x.idx := by
  rw [rec_eq_safeFn cfg safeSpqrChainKey x]; rfl

theorem safeTerm_trWire (cfg : ProjCfg) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔
      SafeTerm cfg x.senderRatchetKey ∧ SafeTerm cfg x.ciphertext ∧ SafeTerm cfg x.pqRatchet := by
  rw [rec_eq_safeFn cfg safeTrWire x]; rfl

end SafeUnfold

/-! ## 4. Forward Projection `projTerm` -/

/-- Edge-case predicate: a non-setup KEM secret whose `gamma` collides with `fillFresh 16 64`. -/
@[expose] noncomputable def isFillKemPk (cfg : ProjCfg) (sk : DY.Bytes) : Prop :=
  sk ≠ randTerm 16 64 ∧
  gamma cfg.interp cfg.SN cfg.gN sk = fillFresh 16 64 ∧
  realKemPk (fillFresh 16 64) ≠ cfg.w.kyberPk

/-- Edge-case predicate: a non-setup KEM rejection secret whose `gamma` collides with `fillFresh 16 64`. -/
@[expose] noncomputable def isFillKemRej (cfg : ProjCfg) (sk : DY.Bytes) : Prop :=
  sk ≠ randTerm 16 64 ∧
  gamma cfg.interp cfg.SN cfg.gN sk = fillFresh 16 64

/-- Edge-case predicate: a non-setup signing nonce whose `gamma` collides with `fillFresh 11/17 64`. -/
@[expose] noncomputable def isFillSign (cfg : ProjCfg) (nonce : DY.Bytes) : Prop :=
  nonce ≠ randTerm 11 64 ∧ nonce ≠ randTerm 17 64 ∧
  (gamma cfg.interp cfg.SN cfg.gN nonce = fillFresh 11 64 ∨
   gamma cfg.interp cfg.SN cfg.gN nonce = fillFresh 17 64)

private def ptRand : DY.Bytes.PartialFunction DY.Random.Random DY.Bytes := fun x _ => x.pack
private def ptLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF DY.Bytes := fun x _ => x.pack
private def ptConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF DY.Bytes :=
  fun x rec => DY.Concat.concat (rec x.lhs) (rec x.rhs)
private def ptDhPk (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF DY.Bytes :=
  fun x rec =>
    if x.sk = randTerm cfg.baseA 32 then cfg.tSpkA
    else DY.DiffieHellman.dhPk (rec x.sk)
private def ptDh (cfg : ProjCfg) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF DY.Bytes :=
  fun x rec =>
    if x.sk = randTerm cfg.baseA 32 then
      match h : x.pk.view? DY.DiffieHellman.DhPk.SubF with
      | some { sk := s } =>
        have hs : sizeOf s ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
          have hv := DY.Bytes.sizeOf_view DY.DiffieHellman.DhPk.SubF x.pk
          rw [h] at hv
          simp only [DY.ALaCarte.FunctorSizeOf.sizeOf] at hv ⊢
          omega
        DY.DiffieHellman.dh cfg.tSpkA (rec s hs)
      | none => DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
    else
      DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
private def ptKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF DY.Bytes :=
  fun x rec => DY.KdfExtract.kdfExtract (rec x.salt) (rec x.ikm)
private def ptSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF DY.Bytes :=
  fun x rec => DY.SymEnc.symEnc (rec x.key) (rec x.iv) (rec x.msg)
private def ptTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF DY.Bytes :=
  fun x rec => DY.Trunc.trunc8 (rec x.input)
private def ptVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF DY.Bytes :=
  fun x rec => ({ x with key := rec x.key } : DY.X25519.Variant.SubF DY.Bytes).pack
open Classical in
private noncomputable def ptKemPk (cfg : ProjCfg) :
    DY.Bytes.PartialFunction DY.PQKem.Pk.SubF DY.Bytes :=
  fun x rec =>
    if x.sk = randTerm (cfg.baseA + 6) 64 then cfg.tPqA
    else if cfg.w.withOpk = true ∧ x.sk = randTerm 26 64 then cfg.tOtB
    else if isFillKemPk cfg x.sk then
      tagTerm cfg.M (fillPayload x.pack) (realKemPk (fillFresh 16 64))
    else DY.PQKem.kemPk (rec x.sk)
private def ptKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF DY.Bytes :=
  fun x rec => ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.Encap.SubF DY.Bytes).pack
private def ptKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF DY.Bytes :=
  fun x rec => ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
open Classical in
private noncomputable def ptKemRej (cfg : ProjCfg) :
    DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF DY.Bytes :=
  fun x rec =>
    if isFillKemRej cfg x.sk then
      tagTerm cfg.M (fillPayload x.pack)
        (cfg.SN.kemDecap (gamma cfg.interp cfg.SN cfg.gN x.sk)
          (gamma cfg.interp cfg.SN cfg.gN x.cipher))
    else ({ sk := rec x.sk, cipher := rec x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack
private def ptVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF DY.Bytes :=
  fun x rec => DY.Signature.vk (rec x.sk)
open Classical in
private noncomputable def ptSign (cfg : ProjCfg) :
    DY.Bytes.PartialFunction DY.Signature.Sign.SubF DY.Bytes :=
  fun x rec =>
    if x.pack = cfg.extraSigSpkA then cfg.tSigSpkA
    else if x.pack = cfg.extraSigPqA then cfg.tSigPqA
    else if cfg.w.withOpk = true ∧ x.pack = extraSigOtB then cfg.tSigOtB
    else if isFillSign cfg x.nonce then
      tagTerm cfg.M (fillPayload x.pack)
        (cfg.SN.sign (gamma cfg.interp cfg.SN cfg.gN x.sk)
          (gamma cfg.interp cfg.SN cfg.gN x.nonce)
          (gamma cfg.interp cfg.SN cfg.gN x.msg))
    else DY.Signature.sign (rec x.sk) (rec x.nonce) (rec x.msg)
private def ptSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF DY.Bytes :=
  fun x rec => ({ authKey := rec x.authKey, params := rec x.params } : DY.Spqr.InitState.SubF DY.Bytes).pack
private def ptSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendState.SubF DY.Bytes).pack
private def ptSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack
private def ptSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack
private def ptSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def ptSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
private def ptSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF DY.Bytes :=
  fun x rec => ({ authKey := rec x.authKey, params := rec x.params, idx := rec x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack
private def ptTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF DY.Bytes :=
  fun x rec =>
    ({ x with senderRatchetKey := rec x.senderRatchetKey, ciphertext := rec x.ciphertext,
              pqRatchet := rec x.pqRatchet } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack

private abbrev ptLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) DY.Bytes
  | 0 => ptLit
private abbrev ptConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) DY.Bytes
  | 0 => ptConcat
private abbrev ptDhFuns (cfg : ProjCfg) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) DY.Bytes
  | 0 => ptDhPk cfg
  | 1 => ptDh cfg
private abbrev ptKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) DY.Bytes
  | 0 => ptKdf
private abbrev ptSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) DY.Bytes
  | 0 => ptSym
private abbrev ptTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) DY.Bytes
  | 0 => ptTrunc
private abbrev ptVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) DY.Bytes
  | 0 => ptVar
private noncomputable abbrev ptKemFuns (cfg : ProjCfg) : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) DY.Bytes
  | 0 => ptKemPk cfg
  | 1 => ptKemEncap
  | 2 => ptKemSS
  | 3 => ptKemRej cfg
private noncomputable abbrev ptSigFuns (cfg : ProjCfg) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) DY.Bytes
  | 0 => ptVk
  | 1 => ptSign cfg
private abbrev ptSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) DY.Bytes
  | 0 => ptSpqrInit
  | 1 => ptSpqrSendSt
  | 2 => ptSpqrSendKey
  | 3 => ptSpqrSendMsg
  | 4 => ptSpqrRecvSt
  | 5 => ptSpqrRecvKey
  | 6 => ptSpqrChainKey
private abbrev ptTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) DY.Bytes
  | 0 => ptTrWire

private noncomputable abbrev ptAllFuns (cfg : ProjCfg) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) DY.Bytes
  | 0 => ptRand
  | 1 => DY.Bytes.PartialFunction.combine ptLitFuns
  | 2 => DY.Bytes.PartialFunction.combine ptConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (ptDhFuns cfg)
  | 4 => DY.Bytes.PartialFunction.combine ptKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ptSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ptTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ptVarFuns
  | 8 => DY.Bytes.PartialFunction.combine (ptKemFuns cfg)
  | 9 => DY.Bytes.PartialFunction.combine (ptSigFuns cfg)
  | 10 => DY.Bytes.PartialFunction.combine ptSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ptTrWireFuns

private noncomputable abbrev projTermFn (cfg : ProjCfg) : DY.Bytes.Function DY.Bytes :=
  DY.Bytes.PartialFunction.combine (ptAllFuns cfg)

/-- Forward projection mapping `keygen` symbolic terms to legacy symbolic terms while preserving
`gamma`, `Bytes.length`, algebraic operations, and injectivity on safe terms of depth `≤ cfg.M`. -/
noncomputable def projTerm (cfg : ProjCfg) (t : DY.Bytes) : DY.Bytes :=
  t.rec (projTermFn cfg)

section ProjTermUnfold
unseal DY.Bytes

private theorem rec_eq_projTermFn (cfg : ProjCfg) {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (pf : DY.Bytes.PartialFunction F DY.Bytes) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (projTermFn cfg) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [projTermFn, ptAllFuns, ptLitFuns, ptConcatFuns, ptDhFuns,
        ptKdfFuns, ptSymFuns, ptTruncFuns, ptVarFuns, ptKemFuns, ptSigFuns, ptSpqrFuns,
        ptTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    projTerm cfg (DY.BytesView.pack x) = pf x (fun y _ => projTerm cfg y) :=
  @DY.Bytes.rec_eq _ F _ _ DY.Bytes pf (projTermFn cfg) hsub x

theorem projTerm_rand (cfg : ProjCfg) (x : DY.Random.Random DY.Bytes) :
    projTerm cfg x.pack = x.pack :=
  rec_eq_projTermFn cfg ptRand x

theorem projTerm_lit (cfg : ProjCfg) (x : DY.Literal.Literal.SubF DY.Bytes) :
    projTerm cfg x.pack = x.pack :=
  rec_eq_projTermFn cfg ptLit x

theorem projTerm_concat (cfg : ProjCfg) (l r : DY.Bytes) :
    projTerm cfg (DY.Concat.concat l r) = DY.Concat.concat (projTerm cfg l) (projTerm cfg r) :=
  rec_eq_projTermFn cfg ptConcat { lhs := l, rhs := r }

theorem projTerm_dhPk (cfg : ProjCfg) (s : DY.Bytes) :
    projTerm cfg (DY.DiffieHellman.dhPk s) =
      if s = randTerm cfg.baseA 32 then cfg.tSpkA
      else DY.DiffieHellman.dhPk (projTerm cfg s) :=
  rec_eq_projTermFn cfg (ptDhPk cfg) { sk := s }

theorem projTerm_dh_pack (cfg : ProjCfg) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if x.sk = randTerm cfg.baseA 32 then
        match x.pk.view? DY.DiffieHellman.DhPk.SubF with
        | some { sk := s } => DY.DiffieHellman.dh cfg.tSpkA (projTerm cfg s)
        | none => DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk)
      else DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
  rw [rec_eq_projTermFn cfg (ptDh cfg) x]
  dsimp only [ptDh]
  split
  · split <;> simp [*]
  · rfl

theorem projTerm_kdf (cfg : ProjCfg) (s i : DY.Bytes) :
    projTerm cfg (DY.KdfExtract.kdfExtract s i) =
      DY.KdfExtract.kdfExtract (projTerm cfg s) (projTerm cfg i) :=
  rec_eq_projTermFn cfg ptKdf { salt := s, ikm := i }

theorem projTerm_sym (cfg : ProjCfg) (k i m : DY.Bytes) :
    projTerm cfg (DY.SymEnc.symEnc k i m) =
      DY.SymEnc.symEnc (projTerm cfg k) (projTerm cfg i) (projTerm cfg m) :=
  rec_eq_projTermFn cfg ptSym { key := k, iv := i, msg := m }

theorem projTerm_trunc (cfg : ProjCfg) (a : DY.Bytes) :
    projTerm cfg (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 (projTerm cfg a) :=
  rec_eq_projTermFn cfg ptTrunc { input := a }

theorem projTerm_var (cfg : ProjCfg) (x : DY.X25519.Variant.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ x with key := projTerm cfg x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptVar x

open Classical in
theorem projTerm_kemPk (cfg : ProjCfg) (s : DY.Bytes) :
    projTerm cfg (DY.PQKem.kemPk s) =
      if s = randTerm (cfg.baseA + 6) 64 then cfg.tPqA
      else if cfg.w.withOpk = true ∧ s = randTerm 26 64 then cfg.tOtB
      else if isFillKemPk cfg s then
        tagTerm cfg.M (fillPayload (DY.PQKem.kemPk s)) (realKemPk (fillFresh 16 64))
      else DY.PQKem.kemPk (projTerm cfg s) :=
  rec_eq_projTermFn cfg (ptKemPk cfg) { sk := s }

theorem projTerm_kemEncap (cfg : ProjCfg) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ pk := projTerm cfg x.pk, entropy := projTerm cfg x.entropy } :
        DY.PQKem.Encap.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptKemEncap x

theorem projTerm_kemSS (cfg : ProjCfg) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ pk := projTerm cfg x.pk, entropy := projTerm cfg x.entropy } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptKemSS x

open Classical in
theorem projTerm_kemRej (cfg : ProjCfg) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if isFillKemRej cfg x.sk then
        tagTerm cfg.M (fillPayload x.pack)
          (cfg.SN.kemDecap (gamma cfg.interp cfg.SN cfg.gN x.sk)
            (gamma cfg.interp cfg.SN cfg.gN x.cipher))
      else ({ sk := projTerm cfg x.sk, cipher := projTerm cfg x.cipher } :
        DY.PQKem.RejKey.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg (ptKemRej cfg) x

theorem projTerm_vk (cfg : ProjCfg) (s : DY.Bytes) :
    projTerm cfg (DY.Signature.vk s) = DY.Signature.vk (projTerm cfg s) :=
  rec_eq_projTermFn cfg ptVk { sk := s }

open Classical in
theorem projTerm_sign (cfg : ProjCfg) (x : DY.Signature.Sign.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if x.pack = cfg.extraSigSpkA then cfg.tSigSpkA
      else if x.pack = cfg.extraSigPqA then cfg.tSigPqA
      else if cfg.w.withOpk = true ∧ x.pack = extraSigOtB then cfg.tSigOtB
      else if isFillSign cfg x.nonce then
        tagTerm cfg.M (fillPayload x.pack)
          (cfg.SN.sign (gamma cfg.interp cfg.SN cfg.gN x.sk)
            (gamma cfg.interp cfg.SN cfg.gN x.nonce)
            (gamma cfg.interp cfg.SN cfg.gN x.msg))
      else DY.Signature.sign (projTerm cfg x.sk) (projTerm cfg x.nonce) (projTerm cfg x.msg) :=
  rec_eq_projTermFn cfg (ptSign cfg) x

theorem projTerm_spqrInit (cfg : ProjCfg) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ authKey := projTerm cfg x.authKey, params := projTerm cfg x.params } :
        DY.Spqr.InitState.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrInit x

theorem projTerm_spqrSendSt (cfg : ProjCfg) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ st := projTerm cfg x.st, coins := projTerm cfg x.coins } :
        DY.Spqr.SendState.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrSendSt x

theorem projTerm_spqrSendKey (cfg : ProjCfg) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ st := projTerm cfg x.st, coins := projTerm cfg x.coins } :
        DY.Spqr.SendKey.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrSendKey x

theorem projTerm_spqrSendMsg (cfg : ProjCfg) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ st := projTerm cfg x.st, coins := projTerm cfg x.coins } :
        DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrSendMsg x

theorem projTerm_spqrRecvSt (cfg : ProjCfg) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ st := projTerm cfg x.st, msg := projTerm cfg x.msg } :
        DY.Spqr.RecvState.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrRecvSt x

theorem projTerm_spqrRecvKey (cfg : ProjCfg) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ st := projTerm cfg x.st, msg := projTerm cfg x.msg } :
        DY.Spqr.RecvKey.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrRecvKey x

theorem projTerm_spqrChainKey (cfg : ProjCfg) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ authKey := projTerm cfg x.authKey, params := projTerm cfg x.params,
         idx := projTerm cfg x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptSpqrChainKey x

theorem projTerm_trWire (cfg : ProjCfg) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    projTerm cfg x.pack =
      ({ x with senderRatchetKey := projTerm cfg x.senderRatchetKey,
                ciphertext := projTerm cfg x.ciphertext,
                pqRatchet := projTerm cfg x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
  rec_eq_projTermFn cfg ptTrWire x

end ProjTermUnfold

/-! ## 5. Left Inverse `unprojTerm` -/

/-- Recognizes the three term shapes (`kemPk` / `sign` / `kemRej`) that `projTerm` can wrap with `fillPayload`. -/
@[expose] def isFillTerm (u : DY.Bytes) : Prop :=
  (u.view? DY.PQKem.Pk.SubF).isSome ∨
  (u.view? DY.Signature.Sign.SubF).isSome ∨
  (u.view? DY.PQKem.RejKey.SubF).isSome

open Classical in
private noncomputable def unprojConcat (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) :
    DY.Bytes.PartialFunction DY.Concat.Concat.SubF DY.Bytes :=
  fun x rec =>
    if x.pack = cfg.tSpkA then cfg.extraPubSpkA
    else if x.pack = cfg.tSigSpkA then cfg.extraSigSpkA
    else if x.pack = cfg.tPqA then cfg.extraPubPqA
    else if x.pack = cfg.tSigPqA then cfg.extraSigPqA
    else if cfg.w.withOpk = true ∧ x.pack = cfg.tOtB then extraPubOtB
    else if cfg.w.withOpk = true ∧ x.pack = cfg.tSigOtB then extraSigOtB
    else
      match x.lhs.view? DY.Literal.Literal.SubF, x.rhs.view? DY.Concat.Concat.SubF with
      | some _, some { lhs := zp, rhs := pay } =>
        if zp = zeroPad cfg.M then
          match pay.view? DY.Concat.Concat.SubF with
          | some { lhs := tag1, rhs := zt } =>
            if tag1 = zeroPad 1 then
              if h : ∃ u, zeroTree u = zt ∧ isFillTerm u ∧ allowFill u then
                Classical.choose h
              else DY.Concat.concat (rec x.lhs) (rec x.rhs)
            else DY.Concat.concat (rec x.lhs) (rec x.rhs)
          | none => DY.Concat.concat (rec x.lhs) (rec x.rhs)
        else DY.Concat.concat (rec x.lhs) (rec x.rhs)
      | _, _ => DY.Concat.concat (rec x.lhs) (rec x.rhs)

private def utDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF DY.Bytes :=
  fun x rec => DY.DiffieHellman.dhPk (rec x.sk)
private def utDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF DY.Bytes :=
  fun x rec => DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
private def utKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF DY.Bytes :=
  fun x rec => DY.PQKem.kemPk (rec x.sk)
private def utKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF DY.Bytes :=
  fun x rec => ({ sk := rec x.sk, cipher := rec x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack
private def utSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF DY.Bytes :=
  fun x rec => DY.Signature.sign (rec x.sk) (rec x.nonce) (rec x.msg)

private noncomputable abbrev utConcatFuns (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) DY.Bytes
  | 0 => unprojConcat cfg allowFill
private abbrev utDhFuns :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) DY.Bytes
  | 0 => utDhPk
  | 1 => utDh
private abbrev utKemFuns :
    (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) DY.Bytes
  | 0 => utKemPk
  | 1 => ptKemEncap
  | 2 => ptKemSS
  | 3 => utKemRej
private abbrev utSigFuns :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) DY.Bytes
  | 0 => ptVk
  | 1 => utSign

private noncomputable abbrev utAllFuns (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) DY.Bytes
  | 0 => ptRand
  | 1 => DY.Bytes.PartialFunction.combine ptLitFuns
  | 2 => DY.Bytes.PartialFunction.combine (utConcatFuns cfg allowFill)
  | 3 => DY.Bytes.PartialFunction.combine utDhFuns
  | 4 => DY.Bytes.PartialFunction.combine ptKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ptSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ptTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ptVarFuns
  | 8 => DY.Bytes.PartialFunction.combine utKemFuns
  | 9 => DY.Bytes.PartialFunction.combine utSigFuns
  | 10 => DY.Bytes.PartialFunction.combine ptSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ptTrWireFuns

private noncomputable abbrev unprojTermFn (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) :
    DY.Bytes.Function DY.Bytes :=
  DY.Bytes.PartialFunction.combine (utAllFuns cfg allowFill)

/-- Left inverse of `projTerm cfg`, parameterized by `allowFill` (`fun _ => True` for injectivity
on all depth-bounded safe terms; `fun u => u.AttackerKnows trN` for reverse `AttackerKnows`). -/
noncomputable def unprojTerm (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Bytes :=
  t.rec (unprojTermFn cfg allowFill)

section UnprojTermUnfold
unseal DY.Bytes

private theorem rec_eq_unprojTermFn (cfg : ProjCfg) (allowFill : DY.Bytes → Prop)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F DY.Bytes) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (unprojTermFn cfg allowFill) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [unprojTermFn, utAllFuns, ptLitFuns, utConcatFuns, utDhFuns,
        ptKdfFuns, ptSymFuns, ptTruncFuns, ptVarFuns, utKemFuns, utSigFuns, ptSpqrFuns,
        ptTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    unprojTerm cfg allowFill (DY.BytesView.pack x) = pf x (fun y _ => unprojTerm cfg allowFill y) :=
  @DY.Bytes.rec_eq _ F _ _ DY.Bytes pf (unprojTermFn cfg allowFill) hsub x

theorem unprojTerm_rand (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Random.Random DY.Bytes) :
    unprojTerm cfg af x.pack = x.pack :=
  rec_eq_unprojTermFn cfg af ptRand x

theorem unprojTerm_lit (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Literal.Literal.SubF DY.Bytes) :
    unprojTerm cfg af x.pack = x.pack :=
  rec_eq_unprojTermFn cfg af ptLit x

open Classical in
theorem unprojTerm_concat (cfg : ProjCfg) (af : DY.Bytes → Prop) (l r : DY.Bytes) :
    unprojTerm cfg af (DY.Concat.concat l r) =
      if DY.Concat.concat l r = cfg.tSpkA then cfg.extraPubSpkA
      else if DY.Concat.concat l r = cfg.tSigSpkA then cfg.extraSigSpkA
      else if DY.Concat.concat l r = cfg.tPqA then cfg.extraPubPqA
      else if DY.Concat.concat l r = cfg.tSigPqA then cfg.extraSigPqA
      else if cfg.w.withOpk = true ∧ DY.Concat.concat l r = cfg.tOtB then extraPubOtB
      else if cfg.w.withOpk = true ∧ DY.Concat.concat l r = cfg.tSigOtB then extraSigOtB
      else
        match l.view? DY.Literal.Literal.SubF, r.view? DY.Concat.Concat.SubF with
        | some _, some { lhs := zp, rhs := pay } =>
          if zp = zeroPad cfg.M then
            match pay.view? DY.Concat.Concat.SubF with
            | some { lhs := tag1, rhs := zt } =>
              if tag1 = zeroPad 1 then
                if h : ∃ u, zeroTree u = zt ∧ isFillTerm u ∧ af u then
                  Classical.choose h
                else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
              else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
            | none => DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
          else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
        | _, _ => DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r) :=
  rec_eq_unprojTermFn cfg af (unprojConcat cfg af) { lhs := l, rhs := r }

theorem unprojTerm_dhPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    unprojTerm cfg af (DY.DiffieHellman.dhPk s) =
      DY.DiffieHellman.dhPk (unprojTerm cfg af s) :=
  rec_eq_unprojTermFn cfg af utDhPk { sk := s }

theorem unprojTerm_dh_pack (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      DY.DiffieHellman.dh (unprojTerm cfg af x.pk) (unprojTerm cfg af x.sk) :=
  rec_eq_unprojTermFn cfg af utDh x

theorem unprojTerm_kdf (cfg : ProjCfg) (af : DY.Bytes → Prop) (s i : DY.Bytes) :
    unprojTerm cfg af (DY.KdfExtract.kdfExtract s i) =
      DY.KdfExtract.kdfExtract (unprojTerm cfg af s) (unprojTerm cfg af i) :=
  rec_eq_unprojTermFn cfg af ptKdf { salt := s, ikm := i }

theorem unprojTerm_sym (cfg : ProjCfg) (af : DY.Bytes → Prop) (k i m : DY.Bytes) :
    unprojTerm cfg af (DY.SymEnc.symEnc k i m) =
      DY.SymEnc.symEnc (unprojTerm cfg af k) (unprojTerm cfg af i) (unprojTerm cfg af m) :=
  rec_eq_unprojTermFn cfg af ptSym { key := k, iv := i, msg := m }

theorem unprojTerm_trunc (cfg : ProjCfg) (af : DY.Bytes → Prop) (a : DY.Bytes) :
    unprojTerm cfg af (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 (unprojTerm cfg af a) :=
  rec_eq_unprojTermFn cfg af ptTrunc { input := a }

theorem unprojTerm_var (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ x with key := unprojTerm cfg af x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptVar x

theorem unprojTerm_kemPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    unprojTerm cfg af (DY.PQKem.kemPk s) = DY.PQKem.kemPk (unprojTerm cfg af s) :=
  rec_eq_unprojTermFn cfg af utKemPk { sk := s }

theorem unprojTerm_kemEncap (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.PQKem.Encap.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ pk := unprojTerm cfg af x.pk, entropy := unprojTerm cfg af x.entropy } :
        DY.PQKem.Encap.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptKemEncap x

theorem unprojTerm_kemSS (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ pk := unprojTerm cfg af x.pk, entropy := unprojTerm cfg af x.entropy } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptKemSS x

theorem unprojTerm_kemRej (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ sk := unprojTerm cfg af x.sk, cipher := unprojTerm cfg af x.cipher } :
        DY.PQKem.RejKey.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af utKemRej x

theorem unprojTerm_vk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    unprojTerm cfg af (DY.Signature.vk s) = DY.Signature.vk (unprojTerm cfg af s) :=
  rec_eq_unprojTermFn cfg af ptVk { sk := s }

theorem unprojTerm_sign (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Signature.Sign.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      DY.Signature.sign (unprojTerm cfg af x.sk) (unprojTerm cfg af x.nonce)
        (unprojTerm cfg af x.msg) :=
  rec_eq_unprojTermFn cfg af utSign x

theorem unprojTerm_spqrInit (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.InitState.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ authKey := unprojTerm cfg af x.authKey, params := unprojTerm cfg af x.params } :
        DY.Spqr.InitState.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrInit x

theorem unprojTerm_spqrSendSt (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.SendState.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ st := unprojTerm cfg af x.st, coins := unprojTerm cfg af x.coins } :
        DY.Spqr.SendState.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrSendSt x

theorem unprojTerm_spqrSendKey (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ st := unprojTerm cfg af x.st, coins := unprojTerm cfg af x.coins } :
        DY.Spqr.SendKey.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrSendKey x

theorem unprojTerm_spqrSendMsg (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ st := unprojTerm cfg af x.st, coins := unprojTerm cfg af x.coins } :
        DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrSendMsg x

theorem unprojTerm_spqrRecvSt (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ st := unprojTerm cfg af x.st, msg := unprojTerm cfg af x.msg } :
        DY.Spqr.RecvState.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrRecvSt x

theorem unprojTerm_spqrRecvKey (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ st := unprojTerm cfg af x.st, msg := unprojTerm cfg af x.msg } :
        DY.Spqr.RecvKey.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrRecvKey x

theorem unprojTerm_spqrChainKey (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ authKey := unprojTerm cfg af x.authKey, params := unprojTerm cfg af x.params,
         idx := unprojTerm cfg af x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptSpqrChainKey x

theorem unprojTerm_trWire (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ x with senderRatchetKey := unprojTerm cfg af x.senderRatchetKey,
                ciphertext := unprojTerm cfg af x.ciphertext,
                pqRatchet := unprojTerm cfg af x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
  rec_eq_unprojTermFn cfg af ptTrWire x

end UnprojTermUnfold

/-! ## 6. Projected Ghost `projGhost` -/

open Classical in
/-- Legacy `Ghost` derived from `cfg.gN`: remaps timestamps `(11, 16, 17)` to `fillFresh 11/16/17 64`
and pulls `addr` through `projTerm` on safe depth-bounded terms. -/
@[expose] noncomputable def projGhost (cfg : ProjCfg) : Ghost where
  σ ts sz :=
    if (ts, sz) = (11, 64) then fillFresh 11 64
    else if (ts, sz) = (16, 64) then fillFresh 16 64
    else if (ts, sz) = (17, 64) then fillFresh 17 64
    else cfg.gN.σ ts sz
  addr w' :=
    if h : ∃ w, SafeTerm cfg w ∧ termDepth w ≤ cfg.M ∧ projTerm cfg w = w' then
      cfg.gN.addr (Classical.choose h)
    else []

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
