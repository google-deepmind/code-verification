/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.SpecLemmas.CliPureBytes

/-!
# `KeygenBoot` to `PqDirInvN` & `PartyPublicMatches` Bridge (`S02`)

Bridges directory-opaque `KeygenBoot` execution of `keygen` from `emptyDirs` + raw byte-copy
out-of-band identity pinning (`pinPeerIdentity`) into `PqDirInvN`, `KeygenPublicMatches`, and
`bundleFromPublic` = `publicBundleOf` equivalence (`A01`).

Proof strategy:
1. Establish byte-level identities aligning `pqKeygenModel` (vector clamping, `le32Val`,
   `stride4Bytes64`, `realXeddsaSignVec`, `djbKey`, `kyberKey`) with `StatementKeygen` /
   `realOpaqueSem` (`clamp`, `decodeLe32`, `stride4Bytes`, `realXeddsaSignSym`, `ecKey`, `kyberKey`).
2. Prove a general `FlatFsEntries` → `optFold` algebra for `filesOf` covering 1-, 2-, and 3-level
   paths (including `public/*` and arbitrary valid ACI UUID `identities/<peer>`).
3. Project `public/*` entries for `keygenBoot_publicMatches` and `keygenBoot_bundleFromPublic_eq`,
   and combine `scrubDir` + `pinPeerIdentity` with `encodeDirForAddrs` for
   `keygenBoot_establishes_pqDirInv`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.BootBridge

open CryptoGames (Party)
open CryptoGames.LibsignalSession (IdentityKey)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaPrims realXeddsaPrimsBase realXeddsaSign realXeddsaSignVec u8Vec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (
  clamp clampByte ecKey pubBytes
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair emptyDir isAciUuid peerOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.SDet (
  normalizePath_dir_nat_suf normalizePath_two toString_nat_seg
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliTurnKg ExternContractsHoldKeygen KeygenBoot KeygenPublicMatches KeygenSetup KeygenSetupWF
  PartyPublicMatches RealPrimsMatchKg ValidBundleChoice bundleFromPublic keygenCoinsLen
  keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce
  keygenOtKyberSeed keygenRegId keygenSpkNonce keygenSpkSec realCliHooksKg realKemPk realOpaqueSem
  realXeddsaSignSym samePath scrubDir pinPeerIdentity
)
open DY.Libsignal.PQXDH.Refinement (bundleU32 decodeLe32)
open DY.Libsignal.Refinement (slice x25519PublicKeySymbol)
open CryptoVerification.E2E (PreKeyBundleFields djbKey keyPairOf)
open CryptoVerification.SignalSession (
  Address DirReadEquiv Inputs KeygenPublicDir Outcome PqKyberKey PqParty addressFile baseKeysFile
  bundleDir coinsFile encodeDirForNoEmptyBaseKeys encodeKeygenOutFor encodePublicDir filesOf
  fsView identityFile identityKeyPairFile isPublicPath keygenTapeLen lastResortKyberPreKeyFile
  le32 le32Val oneTimeKyberPreKeyFile oneTimePreKeyFile pqKeygenModel publicBundleOf
  publicIdentityKeyFile publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile
  publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realPEParams
  registrationIdFile signedPreKeyFile stdioPaths
)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv (
  keygen_public_bundle_eq_publicBundleOf
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  PartyInvN PqBobInvN PqDirInvN coinsOfParty encodeDirForAddrs expectedKyberKey partyTagOf
  peerIkSecOf
)
open Symbolic.Proofs.SpecLemmas.CliPureBytes (clampScalar_idem)

/-! ## 1. Byte-Level Equivalences (`pqKeygenModel` ↔ `StatementKeygen` / `realOpaqueSem`) -/

private theorem toByteVec_toList_of_len {n : Nat} {bs : HwBytes} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  refine List.ext_getElem (by simp [toByteVec, h]) fun i h1 h2 => ?_
  simp [toByteVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem slice_length {bs : HwBytes} {off len : Nat} (h : off + len ≤ bs.length) :
    (slice bs off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

private theorem clampScalar_toList_eq_clamp (v : List.Vector (BitVec 8) 32) :
    (clampScalar v).toList = clamp v.toList := by
  rcases v with ⟨l, hl⟩
  have hrhs : (clampScalar ⟨l, hl⟩).toList =
      (l.set 0 (l[0] &&& 0xf8#8)).set 31 ((l[31] &&& 0x7f#8) ||| 0x40#8) := rfl
  rw [List.Vector.toList_mk, hrhs]
  refine List.ext_getElem (by simp [clamp, hl]) fun i h1 _ => ?_
  simp only [clamp, hl, ↓reduceIte, List.getElem_mapIdx, List.getElem_set, clampByte]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h31 : i = 31
    · subst h31; simp
    · split_ifs <;> first | rfl | omega

private theorem clamp_length_32 {bs : HwBytes} (h : bs.length = 32) :
    (clamp bs).length = 32 := by
  simp [clamp, h]

private theorem clampScalar_toByteVec_eq {bs : HwBytes} (h : bs.length = 32) :
    clampScalar (toByteVec 32 bs) = toByteVec 32 (clamp bs) := by
  apply Subtype.ext
  change (clampScalar (toByteVec 32 bs)).toList = (toByteVec 32 (clamp bs)).toList
  rw [clampScalar_toList_eq_clamp, toByteVec_toList_of_len h,
    toByteVec_toList_of_len (clamp_length_32 h)]

private theorem clamp_clamp_32 {bs : HwBytes} (h : bs.length = 32) :
    clamp (clamp bs) = clamp bs := by
  have h1 := clampScalar_idem (toByteVec 32 bs)
  rw [clampScalar_toByteVec_eq h] at h1
  have h2 := congrArg List.Vector.toList h1
  rw [clampScalar_toList_eq_clamp, toByteVec_toList_of_len (clamp_length_32 h)] at h2
  exact h2

private theorem keyPairOf_pubKey_eq_pubBytes {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (h : bs.length = 32) :
    (keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes.toList =
      pubBytes interp (clamp bs) := by
  have hcl : clampScalar (toByteVec 32 (clamp bs)) = toByteVec 32 (clamp bs) := by
    rw [← clampScalar_toByteVec_eq h, clampScalar_idem]
  have hpk := hmatch.2.2.2.2.1 (toByteVec 32 (clamp bs))
  unfold keyPairOf pubBytes
  simp only [hcl, clamp_clamp_32 h]
  rw [← toByteVec_toList_of_len (clamp_length_32 h), hpk]
  rfl

private theorem djbKey_keyPairOf_eq_ecKey {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (h : bs.length = 32) :
    djbKey (keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes =
      ecKey (pubBytes interp (clamp bs)) := by
  unfold djbKey ecKey
  rw [keyPairOf_pubKey_eq_pubBytes hmatch h]

private theorem pubBytes_clamp_length {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {bs : HwBytes} (h : bs.length = 32) :
    (pubBytes interp (clamp bs)).length = 32 := by
  rw [← keyPairOf_pubKey_eq_pubBytes hmatch h]
  exact (keyPairOf realPEParams.C (toByteVec 32 (clamp bs))).publicKey.bytes.2

private theorem le32Val_eq_decodeLe32 {bs : HwBytes} (h : bs.length = 4) :
    le32Val bs = decodeLe32 bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  unfold le32Val decodeLe32 bundleU32
  simp only [List.getD_cons_zero, List.getD_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i - 8 < 32 := by omega
  have hi16 : i - 16 < 32 := by omega
  have hi24 : i - 24 < 32 := by omega
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hi, hi8, hi16, hi24, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
        BitVec.getLsbD_of_ge b0 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 8 - 8 = i - 16 by omega,
          show i - 16 < 8 by omega,
          BitVec.getLsbD_of_ge b0 i (by omega), BitVec.getLsbD_of_ge b1 (i - 8) (by omega)]
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 8 - 8 = i - 16 by omega,
          show ¬(i - 16 < 8) by omega, show i - 16 - 8 = i - 24 by omega,
          BitVec.getLsbD_of_ge b0 i (by omega), BitVec.getLsbD_of_ge b1 (i - 8) (by omega),
          BitVec.getLsbD_of_ge b2 (i - 16) (by omega)]

private theorem stride4Bytes64_toList (bs : HwBytes) (off : Nat) :
    (CryptoVerification.SignalSession.stride4Bytes64 bs off).toList =
      DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes bs off 64 := by
  refine List.ext_getElem
    (by simp [CryptoVerification.SignalSession.stride4Bytes64,
      DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes])
    fun i h1 _ => ?_
  simp only [CryptoVerification.SignalSession.stride4Bytes64,
    DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes,
    List.Vector.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD]

private theorem realXeddsaPrims_compress_len (P : VerifiedLibraries.Common.EdPoint) :
    (realXeddsaPrims.compress P).length = 32 := by
  simp [realXeddsaPrims, realXeddsaPrimsBase, VerifiedLibraries.Common.encodeEd,
    VerifiedLibraries.Common.natToLeBytes]

private theorem realXeddsaPrims_scalarAdd_len (a b : List UInt8) :
    (realXeddsaPrims.scalarAdd a b).length = 32 := by
  simp [realXeddsaPrims, realXeddsaPrimsBase, CryptoGames.XEdDSA.realScalarAdd,
    VerifiedLibraries.Common.natToLeBytes]

private theorem realXeddsaSign_length (sk m rand : List UInt8) :
    (realXeddsaSign sk m rand).length = 64 := by
  unfold realXeddsaSign
  dsimp only
  simp only [List.length_append, List.length_take, List.length_singleton,
    realXeddsaPrims_compress_len, realXeddsaPrims_scalarAdd_len]
  omega

private theorem realXeddsaSignVec_toList_eq {sk m rand : HwBytes}
    (hsk : sk.length = 32) (hrand : rand.length = 64) :
    (realXeddsaSignVec (toByteVec 32 sk) m (toByteVec 64 rand)).toList =
      realXeddsaSignSym sk rand m := by
  unfold realXeddsaSignVec u8Vec realXeddsaSignSym
  simp only [List.Vector.toList_mk, toByteVec_toList_of_len hsk, toByteVec_toList_of_len hrand]
  have hlen : ((realXeddsaSign (sk.map UInt8.ofBitVec) (m.map UInt8.ofBitVec)
      (rand.map UInt8.ofBitVec)).map UInt8.toBitVec).length = 64 := by
    rw [List.length_map, realXeddsaSign_length]
  rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.take_of_length_le (Nat.le_of_eq hlen)]

private theorem realXeddsaSignVec_eq_toByteVec {sk m rand : HwBytes}
    (hsk : sk.length = 32) (hrand : rand.length = 64) :
    realXeddsaSignVec (toByteVec 32 sk) m (toByteVec 64 rand) =
      toByteVec 64 (realXeddsaSignSym sk rand m) := by
  apply Subtype.ext
  have hlen : (realXeddsaSignSym sk rand m).length = 64 := by
    unfold realXeddsaSignSym
    rw [List.length_map, realXeddsaSign_length]
  change (realXeddsaSignVec (toByteVec 32 sk) m (toByteVec 64 rand)).toList =
    (toByteVec 64 (realXeddsaSignSym sk rand m)).toList
  rw [realXeddsaSignVec_toList_eq hsk hrand, toByteVec_toList_of_len hlen]

private theorem kyber1024KeyPair_fst_length (seed : HwBytes) :
    (kyber1024KeyPair seed).1.length = 1568 := by
  simp [kyber1024KeyPair]

private theorem kyberKey_toByteVec_eq (seed : HwBytes) :
    CryptoVerification.E2E.kyberKey (toByteVec 1568 (kyber1024KeyPair seed).1) =
      DY.Libsignal.Composed.Refinement.kyberKey (realKemPk seed) := by
  unfold CryptoVerification.E2E.kyberKey DY.Libsignal.Composed.Refinement.kyberKey realKemPk
  rw [toByteVec_toList_of_len (kyber1024KeyPair_fst_length seed)]

private theorem cliTextBytes_eq_signalTextBytes (s : String) :
    DY.Libsignal.Composed.Refinement.Cli.textBytes s =
      CryptoVerification.SignalSession.textBytes s := by
  unfold DY.Libsignal.Composed.Refinement.Cli.textBytes
    CryptoVerification.SignalSession.textBytes
    CryptoVerification.LibsignalTripleRatchetRepr.utf8
  refine List.map_congr_left fun b _ => ?_
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 2. Depth-Generic `FlatFsEntries` & `filesOf` Fold Algebra -/

private def FlatFsEntries (files : List (String × HwBytes)) : Prop :=
  (∀ f ∈ files, Arm64.normalizePath f.1 ≠ [] ∧
    Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath) ∧
  (∀ f ∈ files, ∀ g ∈ files,
    Arm64.normalizePath f.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast)

private theorem FlatFsEntries.sublist {l₁ l₂ : List (String × HwBytes)}
    (h : FlatFsEntries l₂) (hsub : ∀ f ∈ l₁, f ∈ l₂) : FlatFsEntries l₁ :=
  ⟨fun f hf => h.1 f (hsub f hf), fun f hf g hg => h.2 f (hsub f hf) g (hsub g hg)⟩

private def fileOfEntry : Option Arm64.FsEntry → Option HwBytes
  | some (.file bs) => some bs
  | _ => none

private def filesFold (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private def optFold (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (init : Option HwBytes) : Option HwBytes :=
  files.foldl (fun acc f => if q == Arm64.normalizePath f.1 then some f.2 else acc) init

private theorem fileOfEntry_empty (q : Arm64.FsPath) :
    fileOfEntry (({} : Arm64.FsState).entries q) = none := by
  show fileOfEntry (if q.isEmpty then some .dir else none) = none
  split <;> rfl

private theorem fileOfEntry_filesFold_dirOnly {files : List (String × HwBytes)} {q : Arm64.FsPath}
    (hne_all : ∀ f ∈ files, q ≠ Arm64.normalizePath f.1)
    (a : Arm64.FsState) (ha : fileOfEntry (a.entries q) = none) :
    fileOfEntry ((filesFold files a).entries q) = none := by
  induction files generalizing a with
  | nil => exact ha
  | cons f fs ih =>
    have hne : (q == Arm64.normalizePath f.1) = false :=
      beq_false_of_ne (hne_all f List.mem_cons_self)
    apply ih (fun x hx => hne_all x (List.mem_cons_of_mem f hx))
    have hfold : fileOfEntry ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = none := by
      clear ih hne_all hne
      induction (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast generalizing a with
      | nil => exact ha
      | cons x xs ih2 =>
        apply ih2
        simp only [Arm64.FsState.setEntry]
        split <;> [rfl; exact ha]
    change fileOfEntry (if q == Arm64.normalizePath f.1 then some (.file f.2) else
      (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = none
    rw [hne]; exact hfold

private theorem fileOfEntry_filesFold_nonDir {files : List (String × HwBytes)} {q : Arm64.FsPath}
    (hnpref : ∀ f ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast)
    (a : Arm64.FsState) :
    fileOfEntry ((filesFold files a).entries q) = optFold files q (fileOfEntry (a.entries q)) := by
  induction files generalizing a with
  | nil => rfl
  | cons f fs ih =>
    have hpref := hnpref f List.mem_cons_self
    have hdir_eq : (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).entries q = a.entries q := by
      clear ih hnpref
      revert hpref
      generalize (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast = ps
      intro hpref
      induction ps generalizing a with
      | nil => rfl
      | cons x xs ih2 =>
        have hqx : q ≠ x := fun h => hpref (h ▸ List.mem_cons_self)
        rw [List.foldl_cons, ih2 _ (fun hm => hpref (List.mem_cons_of_mem x hm))]
        simp [Arm64.FsState.setEntry, hqx]
    let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile f.1 (some (.file f.2))
    have hstep : fileOfEntry (step.entries q) =
        if q == Arm64.normalizePath f.1 then some f.2 else fileOfEntry (a.entries q) := by
      change fileOfEntry (if q == Arm64.normalizePath f.1 then some (.file f.2) else
        (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = _
      rw [hdir_eq]; split <;> rfl
    simpa only [filesFold, optFold, List.foldl_cons, ← hstep] using
      ih (fun x hx => hnpref x (List.mem_cons_of_mem f hx)) step

private theorem optFold_none_of_forall_ne {files : List (String × HwBytes)} {q : Arm64.FsPath}
    (hne : ∀ f ∈ files, q ≠ Arm64.normalizePath f.1) :
    optFold files q none = none := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    simp only [optFold, List.foldl_cons, beq_false_of_ne (hne f List.mem_cons_self),
      Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hne x (List.mem_cons_of_mem f hx))

private theorem optFold_or (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (init : Option HwBytes) :
    optFold files q init = (optFold files q none).or init := by
  induction files generalizing init with
  | nil => simp [optFold]
  | cons f fs ih =>
    change optFold fs q (if q == Arm64.normalizePath f.1 then some f.2 else init) =
      (optFold fs q (if q == Arm64.normalizePath f.1 then some f.2 else none)).or init
    cases heq : q == Arm64.normalizePath f.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih init
    · rw [ih (some f.2), Option.or_assoc]; simp

private theorem optFold_append (l₁ l₂ : List (String × HwBytes)) (q : Arm64.FsPath) :
    optFold (l₁ ++ l₂) q none = (optFold l₂ q none).or (optFold l₁ q none) := by
  unfold optFold
  rw [List.foldl_append]
  exact optFold_or l₂ q (optFold l₁ q none)

private theorem filesOf_eq_optFold_flat {files : List (String × HwBytes)}
    (hflat : FlatFsEntries files) (p : String) :
    filesOf files p = optFold files (Arm64.normalizePath p) none := by
  unfold filesOf fsView
  by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
  · simp only [hstd, ↓reduceIte]
    symm
    exact optFold_none_of_forall_ne fun f hf he => (hflat.1 f hf).2 (he ▸ hstd)
  · simp only [hstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : Arm64.normalizePath p = [] := List.isEmpty_iff.mp hemp
      symm
      exact optFold_none_of_forall_ne fun f hf he => (hflat.1 f hf).1 (he ▸ hnil)
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      change fileOfEntry ((filesFold files {}).entries (Arm64.normalizePath p)) = _
      by_cases hdir : ∃ g ∈ files,
          Arm64.normalizePath p ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast
      · rcases hdir with ⟨g, hg, hmem⟩
        have hne : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1 :=
          fun f hf he => hflat.2 f hf g hg (he ▸ hmem)
        rw [fileOfEntry_filesFold_dirOnly hne _ (fileOfEntry_empty _),
          optFold_none_of_forall_ne hne]
      · have hndir : ∀ g ∈ files,
            Arm64.normalizePath p ∉
              (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
          fun g hg hm => hdir ⟨g, hg, hm⟩
        rw [fileOfEntry_filesFold_nonDir hndir, fileOfEntry_empty]

private theorem filesOf_append_flat {l₁ l₂ : List (String × HwBytes)}
    (hflat : FlatFsEntries (l₁ ++ l₂)) (p : String) :
    filesOf (l₁ ++ l₂) p = (filesOf l₂ p).or (filesOf l₁ p) := by
  have h1 : FlatFsEntries l₁ := hflat.sublist fun f hf => List.mem_append_left l₂ hf
  have h2 : FlatFsEntries l₂ := hflat.sublist fun f hf => List.mem_append_right l₁ hf
  rw [filesOf_eq_optFold_flat hflat, filesOf_eq_optFold_flat h1, filesOf_eq_optFold_flat h2,
    optFold_append]

private theorem filesOf_none_of_forall_ne {files : List (String × HwBytes)}
    (hflat : FlatFsEntries files) {p : String}
    (hne : ∀ f ∈ files, Arm64.normalizePath p ≠ Arm64.normalizePath f.1) :
    filesOf files p = none := by
  rw [filesOf_eq_optFold_flat hflat, optFold_none_of_forall_ne hne]

/-! ## 3. Path Normalization & `FlatFsEntries` for `keygen` Directories -/

private theorem splitSlash_go_cons_ne {c : Char} (cur cs : List Char) (hc : c ≠ '/') :
    Arm64.splitSlash.go cur (c :: cs) = Arm64.splitSlash.go (c :: cur) cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  split
  · contradiction
  · rename_i cs' heq
    injection heq with hc' _
    exact absurd hc' hc
  · rename_i c' cs' _ heq
    injection heq with h1 h2
    subst h1 h2
    rfl

private theorem splitSlash_go_slash (cur cs : List Char) :
    Arm64.splitSlash.go cur ('/' :: cs) =
      String.ofList cur.reverse :: Arm64.splitSlash.go [] cs := by
  conv_lhs => unfold Arm64.splitSlash.go
  rfl

private theorem splitSlash_go_prefix (cur pref rest : List Char) (h : ∀ c ∈ pref, c ≠ '/') :
    Arm64.splitSlash.go cur (pref ++ rest) = Arm64.splitSlash.go (pref.reverse ++ cur) rest := by
  induction pref generalizing cur with
  | nil => rfl
  | cons c tl ih =>
    rw [List.cons_append, splitSlash_go_cons_ne cur _ (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitSlash_go_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    Arm64.splitSlash.go cur cs = [String.ofList (cur.reverse ++ cs)] := by
  induction cs generalizing cur with
  | nil => simp [Arm64.splitSlash.go]
  | cons c tl ih =>
    rw [splitSlash_go_cons_ne cur tl (h c List.mem_cons_self),
      ih (c :: cur) (fun x hx => h x (List.mem_cons_of_mem c hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem normalizePath_public_sub_nat (sub : String)
    (hsub_sl : ∀ c ∈ sub.toList, c ≠ '/')
    (hsub_keep : (!sub.isEmpty && sub != ".") = true) (a : Nat) :
    Arm64.normalizePath ("public/" ++ sub ++ "/" ++ toString a) = ["public", sub, toString a] := by
  obtain ⟨hsl, _, hemp, hndot⟩ := toString_nat_seg a
  have hslash : ∀ c ∈ (toString a).toList, c ≠ '/' := fun c hc he => hsl (he ▸ hc)
  have hgo : Arm64.splitSlash ("public/" ++ sub ++ "/" ++ toString a) =
      ["public", sub, toString a] := by
    unfold Arm64.splitSlash
    simp only [String.toList_append]
    have hpub : "public/".toList = "public".toList ++ ['/'] := by decide
    have hsl' : "/".toList = ['/'] := by decide
    rw [hpub, hsl']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [splitSlash_go_prefix [] "public".toList _ (by decide), splitSlash_go_slash,
      splitSlash_go_prefix [] sub.toList _ hsub_sl, splitSlash_go_slash,
      splitSlash_go_no_slash [] (toString a).toList hslash]
    simp only [List.append_nil, List.reverse_nil, List.nil_append, List.reverse_reverse,
      String.ofList_toList]
  unfold Arm64.normalizePath
  rw [hgo]
  have hpub_keep : (!"public".isEmpty && "public" != ".") = true := by decide
  simp only [List.filter_cons, List.filter_nil, hpub_keep, hsub_keep, hemp, hndot,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem isAciUuid_seg {s : String} (h : isAciUuid s = true) :
    '/' ∉ s.toList ∧ s.isEmpty = false ∧ (s != ".") = true := by
  unfold isAciUuid at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hall⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hi36 : i < 36 := by omega
    have hc := hall i hi36
    have hgetD : s.toList.getD i ' ' = '/' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
    rw [hgetD] at hc
    split_ifs at hc <;> revert hc <;> decide
  · cases he : s.isEmpty
    · rfl
    · have := congrArg String.toList (String.isEmpty_iff.mp he)
      rw [this] at hlen; simp at hlen
  · rw [bne_iff_ne]; intro he
    subst he; simp at hlen

private theorem normalizePath_identityFile {addr : Address} (h : ValidCliAddress addr) :
    Arm64.normalizePath (identityFile addr.name) = ["identities", addr.name] := by
  obtain ⟨hsl, hemp, hdot⟩ := isAciUuid_seg h.1
  have : identityFile addr.name = "identities" ++ "/" ++ addr.name := rfl
  rw [this]
  exact normalizePath_two (by decide) (by decide) (by decide) hsl hemp hdot

private theorem normalizePath_stdio :
    stdioPaths.map Arm64.normalizePath = [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide

private theorem normalizePath_coins : Arm64.normalizePath coinsFile = ["coins"] := by decide
private theorem normalizePath_address : Arm64.normalizePath addressFile = ["address"] := by decide
private theorem normalizePath_idkp :
    Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by decide
private theorem normalizePath_regid :
    Arm64.normalizePath registrationIdFile = ["registration-id"] := by decide
private theorem normalizePath_pub_id :
    Arm64.normalizePath publicIdentityKeyFile = ["public", "identity-key"] := by decide
private theorem normalizePath_pub_reg :
    Arm64.normalizePath publicRegistrationIdFile = ["public", "registration-id"] := by decide
private theorem toString_one : toString (1 : Nat) = "1" := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide)]
  have h1 : "1".toList = ['1'] := by decide
  have hd1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
  simp [h1, hd1]

private theorem normalizePath_pub_spk1 :
    Arm64.normalizePath (publicSignedPreKeyFile 1#32) =
      ["public", "signed-pre-keys", "1"] := by
  change Arm64.normalizePath ("public/" ++ "signed-pre-keys" ++ "/" ++ toString (1 : Nat)) = _
  rw [normalizePath_public_sub_nat "signed-pre-keys" (by decide) (by decide) 1, toString_one]

private theorem normalizePath_pub_klr1 :
    Arm64.normalizePath (publicLastResortKyberPreKeyFile 1#32) =
      ["public", "last-resort-kyber-pre-keys", "1"] := by
  change Arm64.normalizePath ("public/" ++ "last-resort-kyber-pre-keys" ++ "/" ++ toString (1 : Nat)) = _
  rw [normalizePath_public_sub_nat "last-resort-kyber-pre-keys" (by decide) (by decide) 1, toString_one]

private theorem normalizePath_pub_opk_str (a : Nat) :
    Arm64.normalizePath ("public/one-time-pre-keys/" ++ toString a) =
      ["public", "one-time-pre-keys", toString a] :=
  normalizePath_public_sub_nat "one-time-pre-keys" (by decide) (by decide) a

private theorem normalizePath_pub_kot_str (a : Nat) :
    Arm64.normalizePath ("public/one-time-kyber-pre-keys/" ++ toString a) =
      ["public", "one-time-kyber-pre-keys", toString a] :=
  normalizePath_public_sub_nat "one-time-kyber-pre-keys" (by decide) (by decide) a

private theorem normalizePath_pub_opk (id : BitVec 32) :
    Arm64.normalizePath (publicOneTimePreKeyFile id) =
      ["public", "one-time-pre-keys", toString id.toNat] :=
  normalizePath_pub_opk_str id.toNat

private theorem normalizePath_pub_kot (id : BitVec 32) :
    Arm64.normalizePath (publicOneTimeKyberPreKeyFile id) =
      ["public", "one-time-kyber-pre-keys", toString id.toNat] :=
  normalizePath_pub_kot_str id.toNat

private theorem normalizePath_spk (id : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile id) = ["signed-pre-keys", toString id.toNat] := by
  simpa [signedPreKeyFile] using
    normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") id.toNat
      (by decide) (by decide) (by decide) (by decide)

private theorem normalizePath_opk (id : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile id) = ["one-time-pre-keys", toString id.toNat] := by
  simpa [oneTimePreKeyFile] using
    normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") id.toNat
      (by decide) (by decide) (by decide) (by decide)

private theorem normalizePath_kot (id : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile id) =
      ["one-time-kyber-pre-keys", toString id.toNat] := by
  simpa [oneTimeKyberPreKeyFile] using
    normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") id.toNat
      (by decide) (by decide) (by decide) (by decide)

private theorem normalizePath_klr (id : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat] := by
  simpa [lastResortKyberPreKeyFile] using
    normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") id.toNat
      (by decide) (by decide) (by decide) (by decide)

private theorem normalizePath_baseKeys (id : BitVec 32) :
    Arm64.normalizePath (baseKeysFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  simpa [baseKeysFile] using
    normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
      (by decide) (by decide) (by decide) (by decide)

/-- Every entry path in a `keygen` directory (private, `coins`, optional pinned `identities/<peer>`,
and `public/*`) belongs to a fixed set of pairwise prefix-disjoint path shapes. -/
private def IsKeygenPathShape (np : Arm64.FsPath) : Prop :=
  np = ["coins"] ∨ np = ["address"] ∨ np = ["identity-key-pair"] ∨ np = ["registration-id"] ∨
  (∃ s, np = ["identities", s]) ∨
  (∃ s, np = ["signed-pre-keys", s]) ∨
  (∃ s, np = ["one-time-pre-keys", s]) ∨
  (∃ s, np = ["one-time-kyber-pre-keys", s]) ∨
  (∃ s, np = ["last-resort-kyber-pre-keys", s]) ∨
  np = ["public", "identity-key"] ∨
  np = ["public", "registration-id"] ∨
  (∃ s, np = ["public", "signed-pre-keys", s]) ∨
  (∃ s, np = ["public", "last-resort-kyber-pre-keys", s]) ∨
  (∃ s, np = ["public", "one-time-pre-keys", s]) ∨
  (∃ s, np = ["public", "one-time-kyber-pre-keys", s])

private theorem flatFsEntries_of_keygenShape {files : List (String × HwBytes)}
    (h : ∀ f ∈ files, IsKeygenPathShape (Arm64.normalizePath f.1)) :
    FlatFsEntries files := by
  refine ⟨fun f hf => ?_, fun f hf g hg hmem => ?_⟩
  · rcases h f hf with
      h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
      h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rw [h1, normalizePath_stdio] <;> simp
  · have hpref : (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["identities"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["signed-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["one-time-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["one-time-kyber-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["last-resort-kyber-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast = [["public"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast =
          [["public"], ["public", "signed-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast =
          [["public"], ["public", "last-resort-kyber-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast =
          [["public"], ["public", "one-time-pre-keys"]] ∨
        (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast =
          [["public"], ["public", "one-time-kyber-pre-keys"]] := by
      rcases h g hg with
        h2 | h2 | h2 | h2 | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        h2 | h2 | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> simp [Arm64.FsPath.nonEmptyPrefixes]
    rcases h f hf with
      h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
      h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rw [h1] at hmem <;>
      rcases hpref with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
      rw [hp] at hmem <;> simp at hmem

private theorem keygenModel_priv_shape {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} :
    let st := (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
    ∀ f ∈ encodeDirForNoEmptyBaseKeys realPEParams addr st,
      IsKeygenPathShape (Arm64.normalizePath f.1) ∧
      isPublicPath f.1 = false ∧
      samePath f.1 coinsFile = false ∧
      (Arm64.normalizePath f.1).head? ≠ some bundleDir ∧
      (Arm64.normalizePath f.1).head? ≠ some "identities" := by
  intro st f hf
  have hpeer : st.peerId = none := rfl
  have hsess : st.session = none := rfl
  unfold encodeDirForNoEmptyBaseKeys at hf
  rw [hpeer, hsess] at hf
  simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h
  · simp [normalizePath_address, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · simp [normalizePath_idkp, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · simp [normalizePath_regid, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simp [normalizePath_spk, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simp [normalizePath_opk, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    simp [normalizePath_kot, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]
  · rcases h with ⟨l, ⟨⟨i, k, seen⟩, hmem, rfl⟩, hl⟩
    have hseen : seen = [] := by
      change (i, k, seen) ∈ [(1#32, _, [])] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.2.2
    subst hseen
    simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hl
    subst hl
    simp [normalizePath_klr, IsKeygenPathShape, isPublicPath, samePath, normalizePath_coins,
      bundleDir]

private theorem keygenModel_pub_shape {P : Party} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} :
    let pub := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2
    ∀ f ∈ encodePublicDir pub,
      IsKeygenPathShape (Arm64.normalizePath f.1) ∧ isPublicPath f.1 = true := by
  intro pub f hf
  have hspk1 : pub.signedPreKey.1 = 1#32 := rfl
  have hklr1 : pub.lastResort.1 = 1#32 := rfl
  unfold encodePublicDir at hf
  rw [hspk1, hklr1] at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    or_assoc] at hf
  rcases hf with rfl | rfl | rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩
  · simp [normalizePath_pub_id, IsKeygenPathShape, isPublicPath]
  · simp [normalizePath_pub_reg, IsKeygenPathShape, isPublicPath]
  · simp [normalizePath_pub_spk1, IsKeygenPathShape, isPublicPath]
  · simp [normalizePath_pub_klr1, IsKeygenPathShape, isPublicPath]
  · simp [normalizePath_pub_opk, IsKeygenPathShape, isPublicPath]
  · simp [normalizePath_pub_kot, IsKeygenPathShape, isPublicPath]

private theorem keygenOut_flat {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} (coins : HwBytes) :
    FlatFsEntries (encodeKeygenOutFor realPEParams addr
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 coins) := by
  apply flatFsEntries_of_keygenShape
  intro f hf
  unfold encodeKeygenOutFor at hf
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (rfl | hpriv) | hpub
  · simp [normalizePath_coins, IsKeygenPathShape]
  · exact (keygenModel_priv_shape (P := P) (addr := addr) (n := n) (t := t) f hpriv).1
  · exact (keygenModel_pub_shape (P := P) (n := n) (t := t) f hpub).1

private theorem keygenOut_public_eq {P : Party} {addr : Address} {n : Nat}
    {t : List.Vector (BitVec 8) (keygenTapeLen n)} (coins : HwBytes) {p : String}
    (hp : isPublicPath p = true) :
    filesOf (encodeKeygenOutFor realPEParams addr
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
      (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 coins) p =
      filesOf (encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2) p := by
  have hflat := keygenOut_flat (P := P) (addr := addr) (n := n) (t := t) coins
  unfold encodeKeygenOutFor at hflat ⊢
  rw [filesOf_append_flat hflat]
  have hpre : FlatFsEntries ([(coinsFile, coins)] ++
      encodeDirForNoEmptyBaseKeys realPEParams addr
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).1) :=
    hflat.sublist fun f hf => List.mem_append_left _ hf
  have hnone : filesOf ([(coinsFile, coins)] ++
      encodeDirForNoEmptyBaseKeys realPEParams addr
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).1) p = none := by
    apply filesOf_none_of_forall_ne hpre
    intro f hf heq
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with rfl | hpriv
    · unfold isPublicPath at hp
      dsimp only at heq
      rw [heq, normalizePath_coins] at hp; cases hp
    · have hnp := (keygenModel_priv_shape (P := P) (addr := addr) (n := n) (t := t) f hpriv).2.1
      unfold isPublicPath at hp hnp
      rw [heq] at hp
      rw [hp] at hnp; cases hnp
  rw [hnone, Option.or_none]

/-! ## 4. Public Directory Lookup Lemmas (`PartyPublicMatches`) -/

private theorem optFold_unique_hit {files : List (String × HwBytes)} {q : Arm64.FsPath}
    {l₁ l₂ : List (String × HwBytes)} {k : String} {v : HwBytes}
    (hsplit : files = l₁ ++ (k, v) :: l₂)
    (hq : q = Arm64.normalizePath k)
    (hdisj : ∀ f ∈ l₂, q ≠ Arm64.normalizePath f.1) :
    optFold files q none = some v := by
  rw [hsplit, optFold_append]
  have htail : optFold ((k, v) :: l₂) q none = some v := by
    change optFold l₂ q (if q == Arm64.normalizePath k then some v else none) = some v
    simp only [hq, beq_self_eq_true, ↓reduceIte]
    rw [optFold_or, optFold_none_of_forall_ne (hq ▸ hdisj)]
    rfl
  rw [htail]; rfl

private theorem list_range_split {n k : Nat} (hk : k < n) :
    List.range n = List.range k ++ k :: (List.range (n - 1 - k)).map (· + (k + 1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    simp only [List.getElem_range]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      by_cases heq : i = k
      · subst heq; simp
      · obtain ⟨m, hm⟩ : ∃ m, i - k = m + 1 := ⟨i - k - 1, by omega⟩
        simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        omega

private theorem partyPublicMatches_of_keygenModel
    (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp)
    (P : Party) (addr : Address) (n : Nat) (hn : n ≤ 100)
    (coins : HwBytes) (hlen : coins.length = keygenTapeLen n) :
    PartyPublicMatches interp (realOpaqueSem interp) coins n
      (filesOf (encodeKeygenOutFor realPEParams addr
        (pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩).1
        (pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩).2 coins)) := by
  set res := pqKeygenModel realPEParams realXeddsaSignVec P n ⟨coins, hlen⟩
  set st := res.1
  set pub := res.2
  have hcoins_ge : 452 ≤ coins.length := by rw [hlen]; unfold keygenTapeLen; omega
  have hlen_ik : (slice coins 0 32).length = 32 := slice_length (by omega)
  have hlen_reg : (slice coins 32 4).length = 4 := slice_length (by omega)
  have hlen_spk : (slice coins 36 32).length = 32 := slice_length (by omega)
  have hlen_spkN : (slice coins 68 64).length = 64 := slice_length (by omega)
  have hlen_lrN : (slice coins 388 64).length = 64 := slice_length (by omega)
  have hflat_pub : FlatFsEntries (encodePublicDir pub) :=
    flatFsEntries_of_keygenShape fun f hf =>
      (keygenModel_pub_shape (P := P) (n := n) (t := ⟨coins, hlen⟩) f hf).1
  have hpub_eq : ∀ p, isPublicPath p = true →
      filesOf (encodeKeygenOutFor realPEParams addr st pub coins) p =
      optFold (encodePublicDir pub) (Arm64.normalizePath p) none := fun p hp => by
    rw [keygenOut_public_eq (P := P) (addr := addr) (n := n) (t := ⟨coins, hlen⟩) coins hp,
      filesOf_eq_optFold_flat hflat_pub]
  have hik : clampScalar (toByteVec 32 ((coins.drop 0).take 32)) =
      toByteVec 32 (keygenIkSec coins) := clampScalar_toByteVec_eq hlen_ik
  have hspk : clampScalar (toByteVec 32 ((coins.drop 36).take 32)) =
      toByteVec 32 (keygenSpkSec coins) := clampScalar_toByteVec_eq hlen_spk
  have hidPub : djbKey (keyPairOf realPEParams.C
      (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenIkSec coins)) := by
    rw [hik]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_ik
  have hreg : le32Val ((coins.drop 32).take 4) = keygenRegId coins :=
    le32Val_eq_decodeLe32 hlen_reg
  have hspkPub : djbKey (keyPairOf realPEParams.C
      (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes =
      ecKey (pubBytes interp (keygenSpkSec coins)) := by
    rw [hspk]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_spk
  have hspkSig : (realXeddsaSignVec
      (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
      (djbKey (keyPairOf realPEParams.C
        (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes)
      (toByteVec 64 ((coins.drop 68).take 64))).toList =
      realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
        (ecKey (pubBytes interp (keygenSpkSec coins))) := by
    rw [hik, hspkPub]
    exact realXeddsaSignVec_toList_eq (clamp_length_32 hlen_ik) hlen_spkN
  have hlrPub : CryptoVerification.E2E.kyberKey (toByteVec 1568
      (kyber1024KeyPair (CryptoVerification.SignalSession.stride4Bytes64 coins 132).toList).1) =
      DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenLrKyberSeed coins)) := by
    rw [stride4Bytes64_toList]
    exact kyberKey_toByteVec_eq (keygenLrKyberSeed coins)
  have hlrSig : (realXeddsaSignVec
      (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
      (CryptoVerification.E2E.kyberKey (toByteVec 1568
        (kyber1024KeyPair (CryptoVerification.SignalSession.stride4Bytes64 coins 132).toList).1))
      (toByteVec 64 ((coins.drop 388).take 64))).toList =
      realXeddsaSignSym (keygenIkSec coins) (keygenLrKyberNonce coins)
        (DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenLrKyberSeed coins))) := by
    rw [hik, hlrPub]
    exact realXeddsaSignVec_toList_eq (clamp_length_32 hlen_ik) hlen_lrN
  have hspk1 : pub.signedPreKey.1 = 1#32 := rfl
  have hklr1 : pub.lastResort.1 = 1#32 := rfl
  unfold PartyPublicMatches
  dsimp only [realOpaqueSem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `public/identity-key`
    rw [hpub_eq "public/identity-key" (by decide)]
    have hq_id : Arm64.normalizePath "public/identity-key" =
        Arm64.normalizePath publicIdentityKeyFile := rfl
    rw [optFold_unique_hit (l₁ := []) (k := publicIdentityKeyFile)
      (hsplit := by unfold encodePublicDir; rfl) (hq := hq_id)]
    · simp only [pub, res, pqKeygenModel, List.Vector.toList_mk, hidPub]
    · intro f hf
      simp only [List.append_eq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        List.mem_map, or_assoc] at hf
      rw [hspk1, hklr1] at hf
      rcases hf with rfl | rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩ <;>
        simp [hq_id, normalizePath_pub_id, normalizePath_pub_reg, normalizePath_pub_spk1,
          normalizePath_pub_klr1, normalizePath_pub_opk, normalizePath_pub_kot]
  · -- `public/registration-id`
    rw [hpub_eq "public/registration-id" (by decide)]
    have hq_reg : Arm64.normalizePath "public/registration-id" =
        Arm64.normalizePath publicRegistrationIdFile := rfl
    rw [optFold_unique_hit (l₁ := [(publicIdentityKeyFile, pub.identityKey)])
      (k := publicRegistrationIdFile) (hsplit := by unfold encodePublicDir; rfl) (hq := hq_reg)]
    · simp only [pub, res, pqKeygenModel, List.Vector.toList_mk, hreg]
    · intro f hf
      simp only [List.append_eq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        List.mem_map, or_assoc] at hf
      rw [hspk1, hklr1] at hf
      rcases hf with rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩ <;>
        simp [hq_reg, normalizePath_pub_reg, normalizePath_pub_spk1,
          normalizePath_pub_klr1, normalizePath_pub_opk, normalizePath_pub_kot]
  · -- `public/signed-pre-keys/1`
    rw [hpub_eq "public/signed-pre-keys/1" (by decide)]
    have hk_eq : Arm64.normalizePath "public/signed-pre-keys/1" =
        Arm64.normalizePath (publicSignedPreKeyFile 1#32) := by
      rw [normalizePath_pub_spk1]; decide
    rw [optFold_unique_hit
      (l₁ := [(publicIdentityKeyFile, pub.identityKey),
        (publicRegistrationIdFile, le32 pub.regId)])
      (k := publicSignedPreKeyFile pub.signedPreKey.1)
      (hsplit := by unfold encodePublicDir; rfl) (hq := by rw [hspk1]; exact hk_eq)]
    · simp only [pub, res, pqKeygenModel, List.Vector.toList_mk]
      rw [hspkSig, hspkPub]
    · intro f hf
      simp only [List.append_eq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        List.mem_map, or_assoc] at hf
      rw [hklr1] at hf
      rcases hf with rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩ <;>
        simp [hk_eq, normalizePath_pub_spk1, normalizePath_pub_klr1,
          normalizePath_pub_opk, normalizePath_pub_kot]
  · -- `public/last-resort-kyber-pre-keys/1`
    rw [hpub_eq "public/last-resort-kyber-pre-keys/1" (by decide)]
    have hk_eq : Arm64.normalizePath "public/last-resort-kyber-pre-keys/1" =
        Arm64.normalizePath (publicLastResortKyberPreKeyFile 1#32) := by
      rw [normalizePath_pub_klr1]; decide
    rw [optFold_unique_hit
      (l₁ := [(publicIdentityKeyFile, pub.identityKey),
        (publicRegistrationIdFile, le32 pub.regId),
        (publicSignedPreKeyFile pub.signedPreKey.1,
          le32 pub.signedPreKey.1 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2)])
      (k := publicLastResortKyberPreKeyFile pub.lastResort.1)
      (hsplit := by unfold encodePublicDir; rfl) (hq := by rw [hklr1]; exact hk_eq)]
    · simp only [pub, res, pqKeygenModel, List.Vector.toList_mk]
      rw [hlrSig, hlrPub]
    · intro f hf
      simp only [List.append_eq, List.mem_append, List.not_mem_nil, false_or, List.mem_map] at hf
      rcases hf with ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _, _⟩, _, rfl⟩ <;>
        simp [hk_eq, normalizePath_pub_klr1, normalizePath_pub_opk, normalizePath_pub_kot]
  · -- `public/one-time-pre-keys/(k+1)` and `public/one-time-kyber-pre-keys/(k+2)` for `k < n`
    intro k hk
    have hlen_opk : (slice coins (452 + 352 * k) 32).length = 32 := by
      apply slice_length; rw [hlen]; unfold keygenTapeLen; omega
    have hlen_otN : (slice coins (452 + 352 * k + 288) 64).length = 64 := by
      apply slice_length; rw [hlen]; unfold keygenTapeLen; omega
    have hopk : clampScalar (toByteVec 32 ((coins.drop (452 + 352 * k)).take 32)) =
        toByteVec 32 (keygenOpkSec coins k) := clampScalar_toByteVec_eq hlen_opk
    have hopkPub : djbKey (keyPairOf realPEParams.C
        (clampScalar (toByteVec 32 ((coins.drop (452 + 352 * k)).take 32)))).publicKey.bytes =
        ecKey (pubBytes interp (keygenOpkSec coins k)) := by
      rw [hopk]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_opk
    have hotPub : CryptoVerification.E2E.kyberKey (toByteVec 1568
        (kyber1024KeyPair (CryptoVerification.SignalSession.stride4Bytes64 coins
          (452 + 352 * k + 32)).toList).1) =
        DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenOtKyberSeed coins k)) := by
      rw [stride4Bytes64_toList]
      exact kyberKey_toByteVec_eq (keygenOtKyberSeed coins k)
    have hotSig : (realXeddsaSignVec
        (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
        (CryptoVerification.E2E.kyberKey (toByteVec 1568
          (kyber1024KeyPair (CryptoVerification.SignalSession.stride4Bytes64 coins
            (452 + 352 * k + 32)).toList).1))
        (toByteVec 64 ((coins.drop (452 + 352 * k + 288)).take 64))).toList =
        realXeddsaSignSym (keygenIkSec coins) (keygenOtKyberNonce coins k)
          (DY.Libsignal.Composed.Refinement.kyberKey (realKemPk (keygenOtKyberSeed coins k))) := by
      rw [hik, hotPub]
      exact realXeddsaSignVec_toList_eq (clamp_length_32 hlen_ik) hlen_otN
    have hto1 : (BitVec.ofNat 32 (k + 1)).toNat = k + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hto2 : (BitVec.ofNat 32 (k + 2)).toNat = k + 2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    let hdrPub : List (String × HwBytes) :=
      [(publicIdentityKeyFile, pub.identityKey),
       (publicRegistrationIdFile, le32 pub.regId),
       (publicSignedPreKeyFile 1#32, le32 1#32 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2),
       (publicLastResortKyberPreKeyFile 1#32,
         le32 1#32 ++ pub.lastResort.2.1 ++ pub.lastResort.2.2)]
    let fOpk (j : Nat) : String × HwBytes :=
      (publicOneTimePreKeyFile (BitVec.ofNat 32 (j + 1)),
        le32 (BitVec.ofNat 32 (j + 1)) ++
          djbKey (keyPairOf realPEParams.C (clampScalar (toByteVec 32
            ((coins.drop (452 + 352 * j)).take 32)))).publicKey.bytes)
    let fKot (j : Nat) : String × HwBytes :=
      let off := 452 + 352 * j
      let kotId := BitVec.ofNat 32 (j + 2)
      let kotPub := toByteVec 1568
        (kyber1024KeyPair (CryptoVerification.SignalSession.stride4Bytes64 coins
          (off + 32)).toList).1
      let kotSig := realXeddsaSignVec
        (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
        (CryptoVerification.E2E.kyberKey kotPub)
        (toByteVec 64 ((coins.drop (off + 288)).take 64))
      (publicOneTimeKyberPreKeyFile kotId,
        le32 kotId ++ CryptoVerification.E2E.kyberKey kotPub ++ kotSig.toList)
    have hmap_opk : pub.oneTime.map (fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)) =
        (List.range n).map fOpk := by
      simp only [pub, res, pqKeygenModel, List.map_map]; rfl
    have hmap_kot : pub.kyberOneTime.map (fun (id, pk, sig) =>
        (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)) =
        (List.range n).map fKot := by
      simp only [pub, res, pqKeygenModel, List.map_map]; rfl
    constructor
    · -- `public/one-time-pre-keys/(k+1)`
      have hp : isPublicPath ("public/one-time-pre-keys/" ++ toString (k + 1)) = true := by
        unfold isPublicPath; rw [normalizePath_pub_opk_str]; rfl
      rw [hpub_eq _ hp]
      have hsplit : encodePublicDir pub =
          (hdrPub ++ (List.range k).map fOpk) ++
          fOpk k :: (((List.range (n - 1 - k)).map (· + (k + 1))).map fOpk ++
            pub.kyberOneTime.map fun (id, pk, sig) =>
              (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)) := by
        unfold encodePublicDir
        rw [hspk1, hklr1, hmap_opk, list_range_split hk]
        simp only [hdrPub, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      rw [optFold_unique_hit hsplit (by rw [normalizePath_pub_opk_str, normalizePath_pub_opk, hto1])]
      · simp only [hopkPub]
      · intro f hf
        simp only [List.mem_append, List.mem_map] at hf
        rcases hf with ⟨j, ⟨m, hm, rfl⟩, rfl⟩ | ⟨⟨id, _, _⟩, _, rfl⟩
        · rw [List.mem_range] at hm
          dsimp only [fOpk]
          rw [normalizePath_pub_opk_str, normalizePath_pub_opk]
          intro heq
          have hnum := toString_nat_inj (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
          have htoj : (BitVec.ofNat 32 (m + (k + 1) + 1)).toNat = m + (k + 1) + 1 := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          omega
        · rw [normalizePath_pub_opk_str, normalizePath_pub_kot]; simp
    · -- `public/one-time-kyber-pre-keys/(k+2)`
      have hp : isPublicPath ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) = true := by
        unfold isPublicPath; rw [normalizePath_pub_kot_str]; rfl
      rw [hpub_eq _ hp]
      have hsplit : encodePublicDir pub =
          (hdrPub ++ pub.oneTime.map (fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)) ++
            (List.range k).map fKot) ++
          fKot k :: ((List.range (n - 1 - k)).map (· + (k + 1))).map fKot := by
        unfold encodePublicDir
        rw [hspk1, hklr1, hmap_kot, list_range_split hk]
        simp only [hdrPub, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      rw [optFold_unique_hit hsplit (by rw [normalizePath_pub_kot_str, normalizePath_pub_kot, hto2])]
      · rw [hotSig, hotPub]
      · intro f hf
        simp only [List.mem_map] at hf
        rcases hf with ⟨j, ⟨m, hm, rfl⟩, rfl⟩
        rw [List.mem_range] at hm
        dsimp only [fKot]
        rw [normalizePath_pub_kot_str, normalizePath_pub_kot]
        intro heq
        have hnum := toString_nat_inj (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
        have htoj : (BitVec.ofNat 32 (m + (k + 1) + 2)).toNat = m + (k + 1) + 2 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        omega

/-! ## 5. Single-Party `PartyInvN` Bridge (`scrubDir` + `pinPeerIdentity`) -/

private theorem isPublicPath_eq_true_iff {q : String} (h : isPublicPath q = true) :
    ∃ tl, Arm64.normalizePath q = "public" :: tl := by
  unfold isPublicPath at h
  cases hq : Arm64.normalizePath q with
  | nil => rw [hq] at h; cases h
  | cons hd tl =>
    rw [hq] at h
    by_cases hp : hd = "public"
    · exact ⟨tl, by rw [hp]⟩
    · simp [hp] at h

private theorem partyInvN_of_keygen_boot
    (interp : ExternInterpretation)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup)
    (p : Participant)
    (myTag : Party) (myAddr peerAddr : Address)
    (n : Nat) (hn : n ≤ 100)
    (coins peerCoins : HwBytes)
    (hlen : coins.length = keygenTapeLen n)
    (hpeer_len : 32 ≤ peerCoins.length)
    (hpeer_valid : ValidCliAddress peerAddr)
    (hTag : partyTagOf ks p = myTag)
    (hCoins : coinsOfParty ks p = (coins, n))
    (hPeerIk : peerIkSecOf ks p = keygenIkSec peerCoins)
    (hMyAddr : addrOfPair ks.alice ks.aliceAddr ks.bobAddr p = myAddr)
    (hPeerAddr : peerOfPair ks.alice ks.aliceAddr ks.bobAddr p = peerAddr)
    (myRawDir peerRawDir : DirectorySnapshot)
    (hmy_eq : myRawDir = filesOf (encodeKeygenOutFor realPEParams myAddr
      (pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩).1
      (pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩).2 coins))
    (hpeer_pub : peerRawDir "public/identity-key" =
      some (ecKey (pubBytes interp (keygenIkSec peerCoins)))) :
    ∃ st : PqParty, PartyInvN interp realPEParams ks [] p st
      (pinPeerIdentity peerAddr.name (scrubDir peerRawDir) (scrubDir myRawDir)) := by
  set res := pqKeygenModel realPEParams realXeddsaSignVec myTag n ⟨coins, hlen⟩
  set st0 := res.1
  set pub := res.2
  have hcoins_ge : 452 ≤ coins.length := by rw [hlen]; unfold keygenTapeLen; omega
  have hlen_ik : (slice coins 0 32).length = 32 := slice_length (by omega)
  have hlen_reg : (slice coins 32 4).length = 4 := slice_length (by omega)
  have hlen_spk : (slice coins 36 32).length = 32 := slice_length (by omega)
  have hlen_spkN : (slice coins 68 64).length = 64 := slice_length (by omega)
  have hlen_lrN : (slice coins 388 64).length = 64 := slice_length (by omega)
  have hpeer_pk_len : (pubBytes interp (keygenIkSec peerCoins)).length = 32 :=
    pubBytes_clamp_length hmatch (slice_length (by omega))
  have hik : clampScalar (toByteVec 32 ((coins.drop 0).take 32)) =
      toByteVec 32 (keygenIkSec coins) := clampScalar_toByteVec_eq hlen_ik
  have hspk : clampScalar (toByteVec 32 ((coins.drop 36).take 32)) =
      toByteVec 32 (keygenSpkSec coins) := clampScalar_toByteVec_eq hlen_spk
  have hreg : le32Val ((coins.drop 32).take 4) = keygenRegId coins :=
    le32Val_eq_decodeLe32 hlen_reg
  have hspkPub : djbKey (keyPairOf realPEParams.C
      (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes =
      0x05#8 :: pubBytes interp (keygenSpkSec coins) := by
    rw [hspk]; exact djbKey_keyPairOf_eq_ecKey hmatch hlen_spk
  have hspkSig : realXeddsaSignVec
      (clampScalar (toByteVec 32 ((coins.drop 0).take 32)))
      (djbKey (keyPairOf realPEParams.C
        (clampScalar (toByteVec 32 ((coins.drop 36).take 32)))).publicKey.bytes)
      (toByteVec 64 ((coins.drop 68).take 64)) =
      toByteVec 64 (realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
        (0x05#8 :: pubBytes interp (keygenSpkSec coins))) := by
    rw [hik, hspkPub]
    exact realXeddsaSignVec_eq_toByteVec (clamp_length_32 hlen_ik) hlen_spkN
  let peerIdKey : IdentityKey := ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec peerCoins))⟩⟩
  let st : PqParty := { st0 with peerId := some peerIdKey }
  refine ⟨st, ?_⟩
  refine
    { party_eq := by rw [hTag]; rfl
      me_eq := by
        rw [hCoins]
        show st0.me = ⟨toByteVec 32 (keygenIkSec coins), keygenRegId coins⟩
        simp only [st0, res, pqKeygenModel, List.Vector.toList_mk, hik, hreg]
      peerId_eq := by rw [hPeerIk]
      signed_eq := by
        rw [hCoins]
        show st0.signed = [(1#32, ⟨toByteVec 32 (keygenSpkSec coins),
          toByteVec 64 (realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
            (0x05#8 :: pubBytes interp (keygenSpkSec coins))), 0#64⟩)]
        simp only [st0, res, pqKeygenModel, List.Vector.toList_mk]
        rw [hspkSig, hspk]
      oneTime_len := by
        rw [hCoins]
        show st0.oneTime.length = n
        simp [st0, res, pqKeygenModel]
      oneTime_entries := by
        rw [hCoins]
        intro k hk
        left
        have hlen_opk : (slice coins (452 + 352 * k) 32).length = 32 := by
          apply slice_length; rw [hlen]; unfold keygenTapeLen; omega
        have hopk : clampScalar (toByteVec 32 ((coins.drop (452 + 352 * k)).take 32)) =
            toByteVec 32 (keygenOpkSec coins k) := clampScalar_toByteVec_eq hlen_opk
        show st0.oneTime[k]? =
          some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k)))
        simp only [st0, res, pqKeygenModel, List.Vector.toList_mk, List.map_map, List.getElem?_map,
          List.getElem?_range hk, Option.map_some, Function.comp_apply, hopk]
      kyberOneTime_len := by
        rw [hCoins]
        show st0.kyberOneTime.length = n
        simp [st0, res, pqKeygenModel]
      kyberOneTime_entries := by
        rw [hCoins]
        intro k hk
        left
        have hlen_otN : (slice coins (452 + 352 * k + 288) 64).length = 64 := by
          apply slice_length; rw [hlen]; unfold keygenTapeLen; omega
        show st0.kyberOneTime[k]? =
          some (BitVec.ofNat 32 (k + 2),
            some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
              (keygenOtKyberNonce coins k)))
        simp only [st0, res, pqKeygenModel, expectedKyberKey, List.Vector.toList_mk, List.map_map,
          List.getElem?_map, List.getElem?_range hk, Option.map_some, Function.comp_apply,
          stride4Bytes64_toList, hik]
        have hsig_eq : realXeddsaSignVec (toByteVec 32 (keygenIkSec coins))
            (0x08#8 :: (toByteVec 1568 (kyber1024KeyPair
              (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes coins (452 + 352 * k + 32) 64)).1).toList)
            (toByteVec 64 ((coins.drop (452 + 352 * k + 288)).take 64)) =
            toByteVec 64 (realXeddsaSignSym (keygenIkSec coins) (keygenOtKyberNonce coins k)
              (0x08#8 :: (toByteVec 1568 (kyber1024KeyPair (keygenOtKyberSeed coins k)).1).toList)) :=
          realXeddsaSignVec_eq_toByteVec (clamp_length_32 hlen_ik) hlen_otN
        unfold CryptoVerification.E2E.kyberKey
        rw [hsig_eq]
        rfl
      kyberLastResort_inv := by
        rw [hCoins]
        refine ⟨[], ?_, (by intro _ h; cases h), fun _ bk => ?_⟩
        · show st0.kyberLastResort =
            [(1#32, expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
              (keygenLrKyberNonce coins), [])]
          simp only [st0, res, pqKeygenModel, expectedKyberKey, List.Vector.toList_mk,
            stride4Bytes64_toList, hik]
          have hsig_eq : realXeddsaSignVec (toByteVec 32 (keygenIkSec coins))
              (0x08#8 :: (toByteVec 1568 (kyber1024KeyPair
                (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes coins 132 64)).1).toList)
              (toByteVec 64 ((coins.drop 388).take 64)) =
              toByteVec 64 (realXeddsaSignSym (keygenIkSec coins) (keygenLrKyberNonce coins)
                (0x08#8 :: (toByteVec 1568 (kyber1024KeyPair (keygenLrKyberSeed coins)).1).toList)) :=
            realXeddsaSignVec_eq_toByteVec (clamp_length_32 hlen_ik) hlen_lrN
          unfold CryptoVerification.E2E.kyberKey
          rw [hsig_eq]
          rfl
        · constructor
          · intro h; cases h
          · rintro ⟨_, _, h⟩; cases h
      session_reach := by intro x g hs; cases hs
      dir_read_equiv := ?_
      public_matches := ?_ }
  · -- `dir_read_equiv`
    rw [hMyAddr, hPeerAddr]
    have hflat_out := keygenOut_flat (P := myTag) (addr := myAddr) (n := n)
      (t := ⟨coins, hlen⟩) coins
    have hpriv_shape := keygenModel_priv_shape (P := myTag) (addr := myAddr) (n := n)
      (t := ⟨coins, hlen⟩)
    have hpub_shape := keygenModel_pub_shape (P := myTag) (n := n) (t := ⟨coins, hlen⟩)
    have hflat_priv : FlatFsEntries (encodeDirForNoEmptyBaseKeys realPEParams myAddr st0) :=
      hflat_out.sublist fun f hf => by
        unfold encodeKeygenOutFor
        exact List.mem_append_left _ (List.mem_append_right _ hf)
    have hflat_addrs : FlatFsEntries (encodeDirForAddrs realPEParams myAddr peerAddr st) := by
      apply flatFsEntries_of_keygenShape
      intro f hf
      unfold encodeDirForAddrs at hf
      have hsess : st.session = none := rfl
      rw [hsess] at hf
      simp only [st, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
      rcases hf with rfl | rfl | rfl | rfl | h | h | h | h
      · simp [normalizePath_address, IsKeygenPathShape]
      · simp [normalizePath_idkp, IsKeygenPathShape]
      · simp [normalizePath_regid, IsKeygenPathShape]
      · simp [normalizePath_identityFile hpeer_valid, IsKeygenPathShape]
      · rcases h with ⟨⟨i, _⟩, _, rfl⟩; simp [normalizePath_spk, IsKeygenPathShape]
      · rcases h with ⟨⟨i, _⟩, _, rfl⟩; simp [normalizePath_opk, IsKeygenPathShape]
      · rcases h with ⟨⟨i, _⟩, _, rfl⟩; simp [normalizePath_kot, IsKeygenPathShape]
      · rcases h with ⟨l, ⟨⟨i, k, seen⟩, hmem, rfl⟩, hl⟩
        have hseen : seen = [] := by
          change (i, k, seen) ∈ [(1#32, _, [])] at hmem
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          exact hmem.2.2
        subst hseen
        simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hl
        subst hl
        simp [normalizePath_klr, IsKeygenPathShape]
    have haddrs_eq : ∀ q : String,
        filesOf (encodeDirForAddrs realPEParams myAddr peerAddr st) q =
          if samePath q (identityFile peerAddr.name) then some peerIdKey.serialize
          else filesOf (encodeDirForNoEmptyBaseKeys realPEParams myAddr st0) q := by
      intro q
      rw [filesOf_eq_optFold_flat hflat_addrs, filesOf_eq_optFold_flat hflat_priv]
      let hdr := [(addressFile, CryptoVerification.SignalSession.textBytes myAddr.text),
        (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C st0.me.idPriv).publicKey.bytes, st0.me.idPriv.toList⟩),
        (registrationIdFile, le32 st0.me.regId)]
      let tail := st0.signed.map (fun (i, k) =>
          (signedPreKeyFile i, CryptoVerification.SignalSession.signedRecordBytes realPEParams.C i k)) ++
        st0.oneTime.map (fun (i, k) =>
          (oneTimePreKeyFile i, match k with
            | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes realPEParams.C i sk
            | none => [])) ++
        st0.kyberOneTime.map (fun (i, k) =>
          (oneTimeKyberPreKeyFile i, match k with
            | some k => CryptoVerification.SignalSession.kyberRecordBytes i k
            | none => [])) ++
        (st0.kyberLastResort.map fun (i, k, seen) =>
          (lastResortKyberPreKeyFile i, CryptoVerification.SignalSession.kyberRecordBytes i k) ::
            if seen.isEmpty then [] else [(baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten
      have hpriv_split : encodeDirForNoEmptyBaseKeys realPEParams myAddr st0 = hdr ++ tail := by
        unfold encodeDirForNoEmptyBaseKeys
        have hp0 : st0.peerId = none := rfl
        have hs0 : st0.session = none := rfl
        rw [hp0, hs0]
        simp only [hdr, tail, List.append_nil, List.append_assoc]
        rfl
      have haddrs_split : encodeDirForAddrs realPEParams myAddr peerAddr st =
          hdr ++ (identityFile peerAddr.name, peerIdKey.serialize) :: tail := by
        unfold encodeDirForAddrs
        have hs0 : st.session = none := rfl
        rw [hs0]
        simp only [st, hdr, tail, cliTextBytes_eq_signalTextBytes, List.append_nil,
          List.append_assoc, List.cons_append]
        rfl
      have htail_ne : ∀ f ∈ tail,
          Arm64.normalizePath f.1 ≠ Arm64.normalizePath (identityFile peerAddr.name) := by
        intro f hf heq
        have hmem : f ∈ encodeDirForNoEmptyBaseKeys realPEParams myAddr st0 := by
          rw [hpriv_split]; exact List.mem_append_right hdr hf
        have hhd := (hpriv_shape f hmem).2.2.2.2
        rw [heq, normalizePath_identityFile hpeer_valid] at hhd
        exact hhd rfl
      cases hsp : samePath q (identityFile peerAddr.name)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [haddrs_split, hpriv_split, optFold_append, optFold_append]
        have hneq : (Arm64.normalizePath q == Arm64.normalizePath (identityFile peerAddr.name)) = false := by
          simpa [samePath] using hsp
        change (optFold tail (Arm64.normalizePath q)
          (if Arm64.normalizePath q == Arm64.normalizePath (identityFile peerAddr.name)
            then some peerIdKey.serialize else none)).or _ = _
        simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have heq : Arm64.normalizePath q = Arm64.normalizePath (identityFile peerAddr.name) := by
          simpa [samePath] using hsp
        exact optFold_unique_hit haddrs_split heq (fun f hf h => htail_ne f hf (heq ▸ h).symm)
    have hnonpub_eq : ∀ q : String, isPublicPath q = false →
        pinPeerIdentity peerAddr.name (scrubDir peerRawDir) (scrubDir myRawDir) q =
          filesOf (encodeDirForAddrs realPEParams myAddr peerAddr st) q := by
      intro q hnp
      rw [haddrs_eq q]
      unfold pinPeerIdentity
      cases hsp : samePath q (identityFile peerAddr.name)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold scrubDir
        by_cases hsc : (samePath q coinsFile || (Arm64.normalizePath q).head? == some bundleDir) = true
        · simp only [hsc, ↓reduceIte]
          symm
          apply filesOf_none_of_forall_ne hflat_priv
          intro f hf heq
          rcases Bool.or_eq_true _ _ |>.mp hsc with hc | hb
          · have hfc := (hpriv_shape f hf).2.2.1
            unfold samePath at hc hfc
            rw [heq] at hc; rw [hc] at hfc; cases hfc
          · have hfb := (hpriv_shape f hf).2.2.2.1
            rw [heq] at hb
            exact hfb (beq_iff_eq.mp hb)
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
          have hnc : samePath q coinsFile = false := by
            cases h1 : samePath q coinsFile
            · rfl
            · exact absurd (by simp [h1]) hsc
          rw [hmy_eq]
          unfold encodeKeygenOutFor
          rw [filesOf_append_flat hflat_out]
          have hflat_pub : FlatFsEntries (encodePublicDir pub) :=
            hflat_out.sublist fun f hf => List.mem_append_right _ hf
          have hpub_none : filesOf (encodePublicDir pub) q = none := by
            apply filesOf_none_of_forall_ne hflat_pub
            intro f hf heq
            have hfp := (hpub_shape f hf).2
            unfold isPublicPath at hnp hfp
            rw [heq] at hnp; rw [hnp] at hfp; cases hfp
          rw [hpub_none, Option.none_or]
          have hflat_pre : FlatFsEntries ([(coinsFile, coins)] ++
              encodeDirForNoEmptyBaseKeys realPEParams myAddr st0) :=
            hflat_out.sublist fun f hf => List.mem_append_left _ hf
          rw [filesOf_append_flat hflat_pre]
          have hflat_c : FlatFsEntries [(coinsFile, coins)] :=
            hflat_pre.sublist fun f hf => List.mem_append_left _ hf
          have hcoins_none : filesOf [(coinsFile, coins)] q = none := by
            apply filesOf_none_of_forall_ne hflat_c
            intro f hf heq
            rw [List.mem_singleton] at hf; subst hf
            unfold samePath at hnc
            dsimp only at heq
            rw [heq] at hnc
            simp at hnc
          rw [hcoins_none, Option.or_none]
      · simp only [↓reduceIte]
        have hscr_pub : scrubDir peerRawDir "public/identity-key" =
            peerRawDir "public/identity-key" := by
          unfold scrubDir samePath
          have hp : Arm64.normalizePath "public/identity-key" = ["public", "identity-key"] := by decide
          simp [hp, normalizePath_coins, bundleDir]
        rw [hscr_pub, hpeer_pub]
        congr 1
        show ecKey (pubBytes interp (keygenIkSec peerCoins)) = peerIdKey.serialize
        unfold ecKey peerIdKey IdentityKey.serialize CryptoGames.LibsignalSession.PublicKey.serialize
          CryptoGames.LibsignalSession.djbType
        rw [toByteVec_toList_of_len hpeer_pk_len]
        rfl
    refine ⟨fun q hnp _ => hnonpub_eq q hnp, fun i => ?_⟩
    have hbk_np : isPublicPath (baseKeysFile i) = false := by
      unfold isPublicPath; rw [normalizePath_baseKeys]; rfl
    exact congrArg (·.getD []) (hnonpub_eq (baseKeysFile i) hbk_np)
  · -- `public_matches`
    rw [hCoins]
    have hpm_raw := partyPublicMatches_of_keygenModel interp hmatch myTag myAddr n hn coins hlen
    rw [← hmy_eq] at hpm_raw
    have hd_pub : ∀ q, isPublicPath q = true →
        pinPeerIdentity peerAddr.name (scrubDir peerRawDir) (scrubDir myRawDir) q = myRawDir q := by
      intro q hqp
      rcases isPublicPath_eq_true_iff hqp with ⟨tl, hq⟩
      have hne_id : samePath q (identityFile peerAddr.name) = false := by
        unfold samePath; rw [hq, normalizePath_identityFile hpeer_valid]; simp
      have hne_coins : samePath q coinsFile = false := by
        unfold samePath; rw [hq, normalizePath_coins]; simp
      have hne_bundle : ((Arm64.normalizePath q).head? == some bundleDir) = false := by
        rw [hq]; simp [bundleDir]
      unfold pinPeerIdentity scrubDir
      simp [hne_id, hne_coins, hne_bundle]
    rcases hpm_raw with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by rw [hd_pub _ (by decide)]; exact h1,
            by rw [hd_pub _ (by decide)]; exact h2,
            by rw [hd_pub _ (by decide)]; exact h3,
            by rw [hd_pub _ (by decide)]; exact h4,
            fun k hk => ?_⟩
    have hq_opk : isPublicPath ("public/one-time-pre-keys/" ++ toString (k + 1)) = true := by
      unfold isPublicPath; rw [normalizePath_pub_opk_str]; rfl
    have hq_kot : isPublicPath ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) = true := by
      unfold isPublicPath; rw [normalizePath_pub_kot_str]; rfl
    exact ⟨by rw [hd_pub _ hq_opk]; exact (h5 k hk).1,
           by rw [hd_pub _ hq_kot]; exact (h5 k hk).2⟩

/-! ## 6. Public Exported Bridge Theorems (`S02`) -/

/-- Functional contract satisfied by a `keygen` run on arbitrary valid address `addr` and
`0 ≤ n ≤ 100`: whenever `Rel i (some (.exited 0 [] rawDir))` holds on `KeygenInputsFor`, `rawDir`
equals `filesOf (encodeKeygenOutFor realPEParams addr st pub coins)` from `pqKeygenModel`. -/
@[expose] def KeygenRunMatchesModel (Rel : Inputs → Option Outcome → Prop) : Prop :=
  ∀ (P : CryptoGames.Party) (addr : Address) (n : Nat) (coins : HwBytes)
    (i : Inputs) (rawDir : String → Option HwBytes),
    DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress addr →
    n ≤ 100 →
    (hlen : coins.length = keygenTapeLen n) →
    DY.Libsignal.Composed.Refinement.Keygen.KeygenInputsFor addr n coins i →
    Rel i (some (.exited 0 [] rawDir)) →
    let (st, pub) := pqKeygenModel realPEParams CryptoGames.XEdDSA.realXeddsaSignVec P n ⟨coins, hlen⟩
    rawDir = filesOf (encodeKeygenOutFor realPEParams addr st pub coins)

/-- Executing `KeygenBoot` under `KeygenRunMatchesModel` implies `KeygenPublicMatches` against
the closed zero-existential `realOpaqueSem interp`. -/
theorem keygenBoot_publicMatches
    {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel)
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks) :
    KeygenPublicMatches interp ks (realOpaqueSem interp) kb := by
  have _ := hcontracts
  have hrawA := hmod .A ks.aliceAddr ks.nA ks.coinsA kb.inA kb.rawDirA
    hwf.2.1.1 hwf.2.2.1 hwf.2.2.2.2.1 kb.inputsA kb.runA
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB
    hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  dsimp only at hrawA hrawB
  refine ⟨?_, ?_⟩
  · rw [hrawA]
    exact partyPublicMatches_of_keygenModel interp hmatch .A ks.aliceAddr ks.nA
      hwf.2.2.1 ks.coinsA hwf.2.2.2.2.1
  · rw [hrawB]
    exact partyPublicMatches_of_keygenModel interp hmatch .B ks.bobAddr ks.nB
      hwf.2.2.2.1 ks.coinsB hwf.2.2.2.2.2

/-- Executing `KeygenBoot` from `emptyDirs` + `pinPeerIdentity` establishes `PqDirInvN` at the
initial post-boot turn `CliTurnKg.init kb.initDirs` with `accepted = []`. -/
theorem keygenBoot_establishes_pqDirInv
    {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel)
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks) :
    PqDirInvN interp realPEParams ks (CliTurnKg.init kb.initDirs) [] := by
  have hpub := keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb
  have hrawA := hmod .A ks.aliceAddr ks.nA ks.coinsA kb.inA kb.rawDirA
    hwf.2.1.1 hwf.2.2.1 hwf.2.2.2.2.1 kb.inputsA kb.runA
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB
    hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  dsimp only at hrawA hrawB
  have hlenA32 : 32 ≤ ks.coinsA.length := by rw [hwf.2.2.2.2.1]; unfold keygenCoinsLen; omega
  have hlenB32 : 32 ≤ ks.coinsB.length := by rw [hwf.2.2.2.2.2]; unfold keygenCoinsLen; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Alice
    have hA := partyInvN_of_keygen_boot interp hmatch ks ks.alice
      .A ks.aliceAddr ks.bobAddr ks.nA hwf.2.2.1 ks.coinsA ks.coinsB
      hwf.2.2.2.2.1 hlenB32 hwf.2.1.2.1
      (by simp [partyTagOf]) (by simp [coinsOfParty]) (by simp [peerIkSecOf])
      (by simp [addrOfPair]) (by simp [peerOfPair])
      kb.rawDirA kb.rawDirB hrawA hpub.2.1
    simpa only [CliTurnKg.init, KeygenBoot.initDirs, ↓reduceIte] using hA
  · -- Bob
    have hne : ks.bob ≠ ks.alice := Ne.symm hwf.1
    have hB := partyInvN_of_keygen_boot interp hmatch ks ks.bob
      .B ks.bobAddr ks.aliceAddr ks.nB hwf.2.2.2.1 ks.coinsB ks.coinsA
      hwf.2.2.2.2.2 hlenA32 hwf.2.1.1
      (by simp [partyTagOf, hne]) (by simp [coinsOfParty, hne]) (by simp [peerIkSecOf, hne])
      (by simp [addrOfPair, hne]) (by simp [peerOfPair, hne])
      kb.rawDirB kb.rawDirA hrawB hpub.1.1
    simpa only [CliTurnKg.init, PqBobInvN, KeygenBoot.initDirs, hne, ↓reduceIte,
      Bool.false_eq_true] using hB
  · -- Other participants
    intro p hpA hpB
    simp [CliTurnKg.init, KeygenBoot.initDirs, hpA, hpB]

/-- Raw `bundleFromPublic kb.rawDirB kpkChoice opkChoice` equals `filesOf ((publicBundleOf b).files "bundle")`
for a matching `PreKeyBundleFields` `b`. -/
theorem keygenBoot_bundleFromPublic_eq
    {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    ∃ b : PreKeyBundleFields,
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) =
        filesOf ((publicBundleOf b).files "bundle") := by
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB
    hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  dsimp only at hrawB
  have hpub_eq : ∀ p, isPublicPath p = true →
      kb.rawDirB p = filesOf (encodePublicDir
        (pqKeygenModel realPEParams realXeddsaSignVec .B ks.nB
          ⟨ks.coinsB, hwf.2.2.2.2.2⟩).2) p := fun p hp => by
    rw [hrawB]
    exact keygenOut_public_eq (P := .B) (addr := ks.bobAddr) (n := ks.nB)
      (t := ⟨ks.coinsB, hwf.2.2.2.2.2⟩) ks.coinsB hp
  have hpk_id := hpub_eq "public/identity-key" (by decide)
  have hpk_reg := hpub_eq "public/registration-id" (by decide)
  have hpk_spk := hpub_eq "public/signed-pre-keys/1" (by decide)
  have hpk_klr := hpub_eq "public/last-resort-kyber-pre-keys/1" (by decide)
  have hpk_kot : ∀ id, kb.rawDirB ("public/one-time-kyber-pre-keys/" ++ toString id) =
      filesOf (encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec .B ks.nB
        ⟨ks.coinsB, hwf.2.2.2.2.2⟩).2) ("public/one-time-kyber-pre-keys/" ++ toString id) :=
    fun id => hpub_eq _ (by unfold isPublicPath; rw [normalizePath_pub_kot_str]; rfl)
  have hpk_opk : ∀ id, kb.rawDirB ("public/one-time-pre-keys/" ++ toString id) =
      filesOf (encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec .B ks.nB
        ⟨ks.coinsB, hwf.2.2.2.2.2⟩).2) ("public/one-time-pre-keys/" ++ toString id) :=
    fun id => hpub_eq _ (by unfold isPublicPath; rw [normalizePath_pub_opk_str]; rfl)
  rcases kpkChoice with ⟨⟩ | kid <;> rcases opkChoice with _ | oid
  · have hA01 := keygen_public_bundle_eq_publicBundleOf realPEParams realXeddsaSignVec
      .B ks.nB hwf.2.2.2.1 ⟨ks.coinsB, hwf.2.2.2.2.2⟩ none none
    dsimp only at hA01
    rcases hA01 with ⟨b, hb_eq, _⟩
    refine ⟨b, ?_⟩
    rw [← hb_eq]; congr 1
    simp only [bundleFromPublic, hpk_id, hpk_reg, hpk_spk, hpk_klr]
    rfl
  · have hoid : 1 ≤ oid ∧ oid ≤ ks.nB := hchoice.2
    have hA01 := keygen_public_bundle_eq_publicBundleOf realPEParams realXeddsaSignVec
      .B ks.nB hwf.2.2.2.1 ⟨ks.coinsB, hwf.2.2.2.2.2⟩ none (some ⟨oid - 1, by omega⟩)
    dsimp only at hA01
    rcases hA01 with ⟨b, hb_eq, _⟩
    refine ⟨b, ?_⟩
    rw [← hb_eq]; congr 1
    have hstr : s!"public/one-time-pre-keys/{oid - 1 + 1}" =
        "public/one-time-pre-keys/" ++ toString oid := by rw [show oid - 1 + 1 = oid by omega]; rfl
    simp only [bundleFromPublic, hpk_id, hpk_reg, hpk_spk, hpk_klr, hpk_opk]
    rw [hstr]; rfl
  · have hkid : 2 ≤ kid ∧ kid ≤ ks.nB + 1 := hchoice.1
    have hA01 := keygen_public_bundle_eq_publicBundleOf realPEParams realXeddsaSignVec
      .B ks.nB hwf.2.2.2.1 ⟨ks.coinsB, hwf.2.2.2.2.2⟩ (some ⟨kid - 2, by omega⟩) none
    dsimp only at hA01
    rcases hA01 with ⟨b, hb_eq, _⟩
    refine ⟨b, ?_⟩
    rw [← hb_eq]; congr 1
    have hstr : s!"public/one-time-kyber-pre-keys/{kid - 2 + 2}" =
        "public/one-time-kyber-pre-keys/" ++ toString kid := by
      rw [show kid - 2 + 2 = kid by omega]; rfl
    simp only [bundleFromPublic, hpk_id, hpk_reg, hpk_spk, hpk_kot]
    rw [hstr]; rfl
  · have hkid : 2 ≤ kid ∧ kid ≤ ks.nB + 1 := hchoice.1
    have hoid : 1 ≤ oid ∧ oid ≤ ks.nB := hchoice.2
    have hA01 := keygen_public_bundle_eq_publicBundleOf realPEParams realXeddsaSignVec
      .B ks.nB hwf.2.2.2.1 ⟨ks.coinsB, hwf.2.2.2.2.2⟩
      (some ⟨kid - 2, by omega⟩) (some ⟨oid - 1, by omega⟩)
    dsimp only at hA01
    rcases hA01 with ⟨b, hb_eq, _⟩
    refine ⟨b, ?_⟩
    rw [← hb_eq]; congr 1
    have hstrK : s!"public/one-time-kyber-pre-keys/{kid - 2 + 2}" =
        "public/one-time-kyber-pre-keys/" ++ toString kid := by
      rw [show kid - 2 + 2 = kid by omega]; rfl
    have hstrO : s!"public/one-time-pre-keys/{oid - 1 + 1}" =
        "public/one-time-pre-keys/" ++ toString oid := by
      rw [show oid - 1 + 1 = oid by omega]; rfl
    simp only [bundleFromPublic, hpk_id, hpk_reg, hpk_spk, hpk_kot, hpk_opk]
    rw [hstrK, hstrO]; rfl

end Symbolic.Proofs.Keygen.BootBridge
