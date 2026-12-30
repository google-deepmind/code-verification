/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.SymBundle
import LibsignalBinary.Proofs.Crypto.Aes.Base
import LibsignalBinary.Proofs.Crypto.Aes.CbcDec
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs

/-!
# `Wire`, `decode_varint_slow`, `hext_mal`, & Hardware AES Link Bridges (`Cli.LinkExtProtocol1`)

Proves:
1. Pure RFC 4122 equivalence `wire_uuidTryParse_eq` between `Wire.Uuid.uuidTryParse` and
   `LibsignalTripleRatchetRepr.uuidTryParse`,
2. `protocolExtWire_of_loaded` (`ProtocolExtWire` from `RuntimeSatisfiesModule` +
   `WireSatisfiesModule`), `decodeVarintSlow_of_loaded`, and `cliExtMal_holds` /
   `cliExtMal_gib2_holds` discharging `Main.cli_extended_elf_correct_of_link_gib2`'s `hext_mal`,
3. `CliMainStartupCtx` persistent-context projections, zero-`MuslRustLeavesPlacement`
   `cli_features_aes_init_inner_ok`, and `cli_aes256_cbc_decrypt_ok` for
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName MachineRegs AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU8 ptsToU64 emp
  pers_dup pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_mono sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.Process (execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  ErrnoOwn LibcPostInitCtx MuslAllocDepsCtx getauxvalAtom errno_locationAtom
  memcpyAtom memsetAtom memmoveAtom encodeAuxvPairs lookupAuxvFirst
  memcpyUninitSpec memsetUninitSpec getauxval_sym_ok memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngCodeRodataCtx MallocngLibcAuxvCtx freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustAllocZeroedSym rustDeallocSym rustReallocSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open CryptoVerification.LibsignalTripleRatchetRepr (
  hexNibble decodeHex decodeHex32 parseSimple hyphen parseHyphenated urnPrefix uuidTryParse
)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliFullPlacement LibsignalCliCoreLoaded LibsignalCliExtraLoaded
  LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_panicHook
  libsignalCliStaticLoaded_to_cryptoFull libsignalCliStaticLoaded_to_protocolFull
  libsignalCliStaticLoaded_to_protocolExtRo libsignalCliStaticLoaded_to_spqrFull
  libsignalCliStaticLoaded_to_wire libsignalCliStaticLoaded_to_cliAll
  libsignalCliStaticLoaded_to_extra
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Wire.Uuid (
  isAsciiHexByte decodeHexNibble decodeHex32Bytes parseHex32 parseHyphenated36 uuidUrnPrefix UuidTryParseResultOwn
)
open LibsignalBinary.Proofs.Wire.UuidParse (uuidTryParseSpec)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  WireBytesLoadedCtx PromotableEvenVtableLoaded StaticVtableLoaded BytesVtableSlotsLoaded
  promotableEvenVtableSym promotableEvenDropSym bytesFromVecEmptySpec bytesFromVecEvenSpec
  staticDropSpec promotableDropInlineSpec
)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx wireLoadedCtx_to_bytes)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Crypto.SymBundle (CryptoSymLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym AesLoadedCtx getauxvalHwcapSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  featuresAesInitInnerSym featuresAesInitInnerHwSpec getauxval_hwcap_atom_ok hwcapCalleeSpec features_aes_init_inner_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptSym AesCbcHwCtx aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDec (aes_256_cbc_decrypt_uninit_atom_ok)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCoreCtx decodeErrorFromKindSym decodeErrorPushSym bytesFromVecSym decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (ProtocolFullLoadedCtx protocolFullLoadedCtx_to_core)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  MaxLogOffCtx UuidTryParseOutOwn uuidTryParseCallSpec prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  bytesFromVecEmptyCallSpec bytesFromVecEvenCallSpec emptyBytesDropCallSpec promotableEvenDropInlineCallSpec
  ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (kem_public_key_length_sym_ok service_id_parse_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrPrimaryExtra0)
open LibsignalBinary.Proofs.Cli.ParseDefs (kemPublicKeyLengthSym serviceIdParseSym kemPublicKeyLengthSpec serviceIdParseSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliCallocStack)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliInputs0 cliMuslAllocDepsGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  LibsignalCliCoreNoMlKemNoMainLoaded libsignalCliStaticLoaded_to_nonProtocol
  noMlKem_to_core noMlKem_to_cryptoSym noMlKem_to_spqrFull noMlKem_to_wire
  nonProtocol_to_noMlKem
)
open LibsignalBinary.Generated.Wire (
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
)

/-! ## 1. Pure `Wire.Uuid.uuidTryParse` ↔ `LibsignalTripleRatchetRepr.uuidTryParse` Bridge -/

private theorem hexNibble_eq (c : BitVec 8) :
    hexNibble c = if isAsciiHexByte c then some (decodeHexNibble c) else none := by
  revert c; decide

private def decodeHexPairs : List (BitVec 8) → List (BitVec 8)
  | hi :: lo :: rest => ((decodeHexNibble hi <<< 4) ||| decodeHexNibble lo) :: decodeHexPairs rest
  | _ => []

private theorem decodeHex_even : ∀ (k : Nat) (l : List (BitVec 8)),
    l.length = 2 * k →
    decodeHex l = if l.all isAsciiHexByte then some (decodeHexPairs l) else none
  | 0, l, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | k + 1, hi :: lo :: rest, hl => by
    have hrest : rest.length = 2 * k := by simp at hl; omega
    rw [decodeHex, hexNibble_eq hi, hexNibble_eq lo, List.all_cons, List.all_cons, decodeHexPairs]
    by_cases h1 : isAsciiHexByte hi = true
    · by_cases h2 : isAsciiHexByte lo = true
      · simp only [h1, h2, ↓reduceIte, Bool.true_and, bind, Option.bind]
        rw [decodeHex_even k rest hrest]
        by_cases hr : rest.all isAsciiHexByte = true
        · simp [hr, pure]
        · simp [Bool.eq_false_iff.mpr hr]
      · simp [h1, Bool.eq_false_iff.mpr h2, bind, Option.bind]
    · simp [Bool.eq_false_iff.mpr h1, bind, Option.bind]
  | _ + 1, [], hl => by simp at hl
  | _ + 1, [_], hl => by simp at hl; omega

private theorem decodeHexPairs_length_even : ∀ (k : Nat) (l : List (BitVec 8)),
    l.length = 2 * k → (decodeHexPairs l).length = k
  | 0, l, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | k + 1, hi :: lo :: rest, hl => by
    simp only [decodeHexPairs, List.length_cons]
    rw [decodeHexPairs_length_even k rest (by simp at hl; omega)]
  | _ + 1, [], hl => by simp at hl
  | _ + 1, [_], hl => by simp at hl; omega

private theorem decodeHexPairs_getElem : ∀ (k : Nat) (l : List (BitVec 8)) (i : Nat),
    l.length = 2 * k → (hi : i < (decodeHexPairs l).length) →
    (decodeHexPairs l)[i] =
      ((decodeHexNibble (l.getD (2 * i) 0#8) <<< 4) |||
       decodeHexNibble (l.getD (2 * i + 1) 0#8))
  | 0, l, i, hl, hi => by
    rw [decodeHexPairs_length_even 0 l hl] at hi; exact absurd hi (Nat.not_lt_zero _)
  | k + 1, b0 :: b1 :: rest, 0, _, _ => by simp [decodeHexPairs]
  | k + 1, b0 :: b1 :: rest, j + 1, hl, hj => by
    have hrest : rest.length = 2 * k := by simp at hl; omega
    have hj' : j < (decodeHexPairs rest).length := by
      simp only [decodeHexPairs, List.length_cons] at hj; omega
    have hrec := decodeHexPairs_getElem k rest j hrest hj'
    have hidx0 : (b0 :: b1 :: rest).getD (2 * (j + 1)) 0#8 = rest.getD (2 * j) 0#8 := by
      rw [show 2 * (j + 1) = (2 * j) + 2 from by omega]; rfl
    have hidx1 : (b0 :: b1 :: rest).getD (2 * (j + 1) + 1) 0#8 = rest.getD (2 * j + 1) 0#8 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from by omega]; rfl
    rw [hidx0, hidx1]; exact hrec
  | _ + 1, [], _, hl, _ => by simp at hl
  | _ + 1, [_], _, hl, _ => by simp at hl; omega

private theorem map_toList_vecIf (o : Option (List (BitVec 8)))
    (f : (bs : List (BitVec 8)) → bs.length = 16 → List.Vector (BitVec 8) 16)
    (hf : ∀ bs h, (f bs h).toList = bs) :
    (o.bind fun bs => if h : bs.length = 16 then some (f bs h) else none).map List.Vector.toList =
      match o with
      | some bs => if bs.length = 16 then some bs else none
      | none => none := by
  cases o with
  | none => rfl
  | some bs =>
    dsimp only [Option.bind]
    split
    · next h => simp [hf bs h]
    · simp

private theorem decodeHex32_eq (hex : List (BitVec 8)) (h32 : hex.length = 32) :
    (decodeHex32 hex).map List.Vector.toList =
      if hex.all isAsciiHexByte then some (decodeHex32Bytes hex) else none := by
  have h1 := map_toList_vecIf (decodeHex hex) (fun bs h => (Subtype.mk bs h : List.Vector (BitVec 8) 16))
    (fun _ _ => rfl)
  change (decodeHex32 hex).map List.Vector.toList = _ at h1
  rw [h1, decodeHex_even 16 hex h32]
  have hlen := decodeHexPairs_length_even 16 hex h32
  have heq : decodeHexPairs hex = decodeHex32Bytes hex := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 _
      rw [decodeHexPairs_getElem 16 hex i h32 hi1]
      simp [decodeHex32Bytes]
  by_cases ha : hex.all isAsciiHexByte = true
  · simp [ha, heq]
  · simp [Bool.eq_false_iff.mpr ha]

private theorem getD_eq_some_iff {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 8}
    (hlt : idx < bs.length) :
    (bs.getD idx 0#8 == v) = true ↔ bs[idx]? = some v := by
  rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp [beq_iff_eq]

private theorem parseHyphenated36_eq (s : List (BitVec 8)) :
    parseHyphenated36 s = (parseHyphenated s).map List.Vector.toList := by
  unfold parseHyphenated36 parseHyphenated
  by_cases h36 : s.length = 36
  · have h8 := getD_eq_some_iff (bs := s) (idx := 8) (v := 0x2d#8) (by omega)
    have h13 := getD_eq_some_iff (bs := s) (idx := 13) (v := 0x2d#8) (by omega)
    have h18 := getD_eq_some_iff (bs := s) (idx := 18) (v := 0x2d#8) (by omega)
    have h23 := getD_eq_some_iff (bs := s) (idx := 23) (v := 0x2d#8) (by omega)
    have hdrop24 : (s.drop 24).take 12 = s.drop 24 :=
      List.take_of_length_le (by simp [h36])
    have hg32 : (s.take 8 ++ (s.drop 9).take 4 ++ (s.drop 14).take 4 ++
        (s.drop 19).take 4 ++ s.drop 24).length = 32 := by
      simp [List.length_append, List.length_take, List.length_drop, h36]
    rw [hdrop24]
    by_cases hh : s[8]? = some hyphen ∧ s[13]? = some hyphen ∧
        s[18]? = some hyphen ∧ s[23]? = some hyphen
    · rcases hh with ⟨e8, e13, e18, e23⟩
      have b8 : (s.getD 8 0#8 == 0x2d#8) = true := h8.mpr e8
      have b13 : (s.getD 13 0#8 == 0x2d#8) = true := h13.mpr e13
      have b18 : (s.getD 18 0#8 == 0x2d#8) = true := h18.mpr e18
      have b23 : (s.getD 23 0#8 == 0x2d#8) = true := h23.mpr e23
      simp only [h36, beq_self_eq_true, b8, b13, b18, b23, e8, e13, e18, e23,
        Bool.true_and, and_self, ↓reduceIte]
      unfold parseHex32
      simp only [hg32, beq_self_eq_true, Bool.true_and]
      exact (decodeHex32_eq _ hg32).symm
    · have hbf : (s.length == 36 && s.getD 8 0#8 == 0x2d#8 && s.getD 13 0#8 == 0x2d#8 &&
          s.getD 18 0#8 == 0x2d#8 && s.getD 23 0#8 == 0x2d#8) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, h8, h13, h18, h23] at ht
        exact hh ⟨ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
      have hprop : ¬(s.length = 36 ∧ s[8]? = some hyphen ∧ s[13]? = some hyphen ∧
          s[18]? = some hyphen ∧ s[23]? = some hyphen) := fun h => hh h.2
      rw [hbf]; simp only [hprop, Bool.false_eq_true, ↓reduceIte]; rfl
  · have hbf : (s.length == 36) = false := beq_false_of_ne h36
    have hprop : ¬(s.length = 36 ∧ s[8]? = some hyphen ∧ s[13]? = some hyphen ∧
        s[18]? = some hyphen ∧ s[23]? = some hyphen) := fun h => h36 h.1
    simp only [hbf, hprop, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i acc = acc.reverse ++ arr.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]; split
  · next hlt =>
    have hg : (⟨arr⟩ : ByteArray).get! i = arr.toList[i] := by
      show arr[i]! = arr.toList[i]; rw [getElem!_pos arr i hlt, Array.getElem_toList]
    rw [byteArray_loop_eq arr (i + 1) _, List.reverse_cons, List.append_assoc,
      List.singleton_append, hg, ← List.drop_eq_getElem_cons (hlt : i < arr.toList.length)]
  · next hge => simp [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)]
termination_by arr.size - i
decreasing_by exact Nat.sub_lt_sub_left ‹i < (⟨arr⟩ : ByteArray).size› (Nat.lt_succ_self i)

theorem wire_uuidTryParse_eq (bs : List (BitVec 8)) :
    Wire.Uuid.uuidTryParse bs = (uuidTryParse bs).map List.Vector.toList := by
  unfold Wire.Uuid.uuidTryParse uuidTryParse
  by_cases h32 : bs.length = 32
  · simp only [h32, beq_self_eq_true, ↓reduceIte, parseSimple, parseHex32, Bool.true_and]
    exact (decodeHex32_eq bs h32).symm
  · simp only [beq_false_of_ne h32, Bool.false_eq_true, h32, ↓reduceIte]
    by_cases h36 : bs.length = 36
    · simp only [h36, beq_self_eq_true, ↓reduceIte]
      exact parseHyphenated36_eq bs
    · simp only [beq_false_of_ne h36, Bool.false_eq_true, h36, ↓reduceIte]
      by_cases h38 : bs.length = 38
      · simp only [h38, beq_self_eq_true, ↓reduceIte, true_and]
        have hhead0 : bs.head? = bs[0]? := by cases bs <;> rfl
        have h0 : (bs.getD 0 0#8 == 0x7b#8) = true ↔ bs.head? = some 0x7b#8 := by
          rw [hhead0]; exact getD_eq_some_iff (by omega)
        have h37 : (bs.getD 37 0#8 == 0x7d#8) = true ↔ bs.getLast? = some 0x7d#8 := by
          have hlast : bs.getLast? = bs[37]? := by
            rw [List.getLast?_eq_getElem?, h38]
          rw [hlast]; exact getD_eq_some_iff (by omega)
        by_cases hbr : bs.head? = some 0x7b#8 ∧ bs.getLast? = some 0x7d#8
        · simp only [h0.mpr hbr.1, h37.mpr hbr.2, hbr.1, hbr.2, Bool.and_self, and_self, ↓reduceIte]
          exact parseHyphenated36_eq ((bs.drop 1).take 36)
        · have hbf : (bs.getD 0 0#8 == 0x7b#8 && bs.getD 37 0#8 == 0x7d#8) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, h0, h37] at ht; exact hbr ht
          rw [hbf]; simp only [hbr, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne h38, Bool.false_eq_true, h38, false_and, ↓reduceIte]
        by_cases h45 : bs.length = 45
        · have hurn_eq : urnPrefix = uuidUrnPrefix := by
            have hba (b : ByteArray) : b.toList = b.data.toList := by
              cases b with | mk arr => rw [ByteArray.toList.eq_1, byteArray_loop_eq arr 0 []]; simp
            unfold urnPrefix CryptoVerification.LibsignalTripleRatchetRepr.utf8
            rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode.eq_1,
              hba]
            dsimp only
            rw [String.utf8EncodeChar_eq_utf8EncodeCharFast]
            decide
          have hurn_len : urnPrefix.length = 9 := by rw [hurn_eq]; rfl
          have hpfx : (bs.take 9 == uuidUrnPrefix) = true ↔ urnPrefix.isPrefixOf bs = true := by
            rw [hurn_eq, List.isPrefixOf_iff_prefix, beq_iff_eq]
            refine ⟨fun h => ⟨bs.drop 9, by rw [← h, List.take_append_drop]⟩, ?_⟩
            rintro ⟨t, rfl⟩
            have hl : uuidUrnPrefix.length = 9 := rfl
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          simp only [h45, beq_self_eq_true, ↓reduceIte, true_and, hurn_len]
          by_cases hp : urnPrefix.isPrefixOf bs = true
          · simp only [hpfx.mpr hp, hp, ↓reduceIte]
            exact parseHyphenated36_eq (bs.drop 9)
          · have hbf : (bs.take 9 == uuidUrnPrefix) = false := by
              rw [Bool.eq_false_iff]; exact fun ht => hp (hpfx.mp ht)
            rw [hbf]; simp only [hp, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [beq_false_of_ne h45, Bool.false_eq_true, h45, false_and, ↓reduceIte]; rfl

/-! ## 2. `ProtocolExtWire`, `decode_varint_slow`, & `cliExtMal_holds` -/

private theorem prostInnerOwn_wire_eq (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat)
    (es : List LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackEntry) :
    LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes cap
      (es.map fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩) =
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn ProstDecodeErrorInnerOwn
    LibsignalBinary.Proofs.Wire.Prost.ProstStackBufOwn
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn
  have hbs : LibsignalBinary.Proofs.Wire.Prost.prostStackBytes
      (es.map fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩) =
      LibsignalBinary.Proofs.Protocol.DefsLayout.prostStackBytes es := by
    induction es with
    | nil => rfl
    | cons e tl ih =>
      dsimp only [List.map, LibsignalBinary.Proofs.Wire.Prost.prostStackBytes,
        LibsignalBinary.Proofs.Protocol.DefsLayout.prostStackBytes,
        LibsignalBinary.Proofs.Wire.Prost.prostStackEntryBytes,
        LibsignalBinary.Proofs.Protocol.DefsLayout.prostStackEntryBytes]
      rw [ih]
  simp only [List.length_map, List.map_eq_nil_iff, hbs]

/-- Discharges `ProtocolExtWire onExit pl ctx m` from `RuntimeSatisfiesModule` and
`WireSatisfiesModule` for any `m : MallocngIface onExit pl` with `64 ≤ m.reallocStackNeed`. -/
theorem protocolExtWire_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : RuntimeSatisfiesModule pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hwire : WireSatisfiesModule pl) (hw_ctx : ctx ⊢ WireLoadedCtx pl)
    (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx)
    (h64 : 64 ≤ m.reallocStackNeed) :
    ProtocolExtWire onExit pl ctx m := by
  have hb_ctx : ctx ⊢ WireBytesLoadedCtx pl := wireLoadedCtx_to_bytes hw_ctx
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  refine
    { uuid_try_parse_ok := fun strPtr sretPtr dq str => ?_
      prost_err_from_ok := fun kindPtr dq kindBytes pa sa => ?_
      prost_err_push_ok := fun selfPtr dq boxPtr kindBytes cap es entry pa sa => ?_
      bytes_empty_and_even := ?_ }
  · have hok := hwire.uuid_try_parse_ok (onExit := onExit) sretPtr strPtr dq str hw_ctx
    refine AbiCallOk.conseq (by dsimp [uuidTryParseSpec, uuidTryParseCallSpec]; omega)
      (fun _ => ?_) (fun _ _ => ?_) hok
    · dsimp only [uuidTryParseSpec, uuidTryParseCallSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hlen, hstr_bnd, _, hsret_bnd⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, hsret_bnd, hstr_bnd, hlen⟩ (by sep_perm)
    · dsimp only [uuidTryParseSpec, uuidTryParseCallSpec]
      rw [wire_uuidTryParse_eq str]
      refine sepConj_mono_right _ ?_
      cases uuidTryParse str with
      | some u =>
        dsimp only [Option.map, UuidTryParseResultOwn, UuidTryParseOutOwn]
        exact pure_sepConj_elim_left fun _ => Entails.rfl
      | none =>
        dsimp only [Option.map, UuidTryParseResultOwn, UuidTryParseOutOwn]
        refine Entails.trans ?_ (sepExists_intro _ 6#32)
        exact pure_sepConj_intro_left (by decide : (6#32 : BitVec 32) ≠ 0xffffffff#32) Entails.rfl
  · have halloc := hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx
    have hok := hwire.prost_decode_error_from_ok m.Heap m.Block kindPtr dq kindBytes
      pa sa m.mallocStackNeed hw_ctx hshim halloc
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ rb' => ?_) hok
    · dsimp [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec, prostDecodeErrorFromCallSpec]
      exact Nat.le_refl _
    · dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec, prostDecodeErrorFromCallSpec]
      exact Entails.rfl
    · dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec,
        prostDecodeErrorFromCallSpec]
      have heq := prostInnerOwn_wire_eq m.Block rb'.x0 kindBytes 0 []
      dsimp only [List.map] at heq; rw [heq]; exact Entails.rfl
  · let fMap : LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackEntry →
        LibsignalBinary.Proofs.Wire.Prost.ProstStackEntry :=
      fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩
    have halloc := hrt.rust_alloc_ok m pa sa hrt_ctx hm_ctx
    have hmax : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by
      simp only [Nat.max_def]; repeat' (first | omega | split)
    have hr_ok : ∀ oldPtr, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr
          (LibsignalBinary.Proofs.Wire.Prost.prostStackBytes (es.map fMap))
          (32 * cap) pa sa m.reallocStackNeed) := fun oldPtr => by
      have h1 := hrt.rust_realloc_ok m oldPtr
        (LibsignalBinary.Proofs.Wire.Prost.prostStackBytes (es.map fMap)) (32 * cap) pa sa hrt_ctx hm_ctx
      rwa [hmax] at h1
    have hok := hwire.prost_decode_error_push_ok m.Heap m.Block selfPtr dq boxPtr kindBytes
      cap (es.map fMap) (fMap entry) pa sa m.mallocStackNeed m.reallocStackNeed
      hw_ctx hshim halloc hr_ok
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
    · dsimp [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorPushSpec, prostDecodeErrorPushCallSpec]
      exact Nat.le_refl _
    · dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorPushSpec,
        prostDecodeErrorPushCallSpec,
        LibsignalBinary.Proofs.Wire.Prost.ProstPushBudgetOk,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstPushBudgetOk,
        LibsignalBinary.Proofs.Wire.Prost.prostRawVecGrowOneCap,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostRawVecGrowOneCap,
        LibsignalBinary.Proofs.Wire.Prost.ProstGrowBudgetOk,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.ProstGrowBudgetOk]
      rw [List.length_map, prostInnerOwn_wire_eq]; exact Entails.rfl
    · dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorPushSpec,
        prostDecodeErrorPushCallSpec,
        LibsignalBinary.Proofs.Wire.Prost.prostPushCapAfter,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostPushCapAfter,
        LibsignalBinary.Proofs.Wire.Prost.prostPushPhysAfter,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostPushPhysAfter,
        LibsignalBinary.Proofs.Wire.Prost.prostPushSlotsAfter,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostPushSlotsAfter,
        LibsignalBinary.Proofs.Wire.Prost.prostRawVecGrowOneCap,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostRawVecGrowOneCap,
        LibsignalBinary.Proofs.Wire.Prost.prostGrowPhysAfter,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowPhysAfter,
        LibsignalBinary.Proofs.Wire.Prost.prostGrowSlotsAfter,
        LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostGrowSlotsAfter]
      have hmap_app : es.map fMap ++ [fMap entry] = (es ++ [entry]).map fMap := by simp
      rw [List.length_map, hmap_app, prostInnerOwn_wire_eq]; exact Entails.rfl
  · refine ⟨pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id,
      pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id,
      pl.symAddr promotableEvenVtableSym,
      pl.symAddr promotableEvenDropSym, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Entails.trans (Entails.trans hb_ctx hwire.bytes.static_vtable_ok) ?_
      unfold StaticVtableLoaded BytesVtableSlotsLoaded; sep_cancel
    · refine Entails.trans (Entails.trans hb_ctx hwire.bytes.promotable_even_vtable_ok) ?_
      unfold PromotableEvenVtableLoaded BytesVtableSlotsLoaded; sep_cancel
    · intro vecPtr bufPtr sretPtr dq
      have hok := hwire.bytes.from_vec_empty_ok (onExit := onExit) vecPtr bufPtr sretPtr dq hb_ctx
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
      · dsimp [bytesFromVecEmptySpec, bytesFromVecEmptyCallSpec]; omega
      · dsimp only [bytesFromVecEmptySpec, bytesFromVecEmptyCallSpec,
          LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn]; exact Entails.rfl
      · dsimp only [bytesFromVecEmptySpec, bytesFromVecEmptyCallSpec,
          LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Wire.BytesDefs.BytesValOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.BytesValOwn]; exact Entails.rfl
    · intro vecPtr bufPtr sretPtr len dq
      have hok := hwire.bytes.from_vec_even_ok (onExit := onExit) vecPtr bufPtr sretPtr len dq hb_ctx
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
      · dsimp [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec]; omega
      · dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec,
          LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn]; exact Entails.rfl
      · dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec,
          LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn,
          LibsignalBinary.Proofs.Wire.BytesDefs.BytesValOwn,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.BytesValOwn]; exact Entails.rfl
    · intro dataVal slicePtr len
      have hok := hwire.bytes.static_drop_ok (onExit := onExit) hb_ctx
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
      · dsimp [staticDropSpec, emptyBytesDropCallSpec]; omega
      · dsimp only [staticDropSpec, emptyBytesDropCallSpec]
        exact AtomSep.pure_elim fun _ => Entails.rfl
      · dsimp only [staticDropSpec, emptyBytesDropCallSpec]; exact Entails.rfl
    · intro dataVal slicePtr off len pa sa
      have hok := hwire.bytes.promotable_even_drop_inline_ok m.Heap m.Block
        dataVal slicePtr off len pa sa m.freeStackNeed hb_ctx
        (hrt.rust_dealloc_block_ok m (dataVal &&& 0xfffffffffffffffe#64) (off + len) pa sa hrt_ctx hm_ctx)
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
      · dsimp [promotableDropInlineSpec, promotableEvenDropInlineCallSpec]; exact Nat.le_refl _
      · dsimp only [promotableDropInlineSpec, promotableEvenDropInlineCallSpec]; exact Entails.rfl
      · dsimp only [promotableDropInlineSpec, promotableEvenDropInlineCallSpec]; exact Entails.rfl

theorem spqrFullLoadedCtx_to_varintSlow {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ SpqrFullLoadedCtx pl) : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl :=
  Entails.trans h (by
    unfold SpqrFullLoadedCtx SpqrPrimaryExtra0
    sep_cancel)

/-- Discharges `hext_mal` (`kem_public_key_length`, `service_id_parse`, `ProtocolExtWire`, and
`decode_varint_slow`) from `CliNonProtocolNoMlKemLoaded` and `ProtocolCoreCtx` for any `m` with
`64 ≤ m.reallocStackNeed`. -/
theorem cliExtMal_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (m : MallocngIface onExit pl)
    (hload : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hp_core : ctx ⊢ ProtocolCoreCtx pl)
    (hm : ctx ⊢ m.Ctx) (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) := by
  have hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (noMlKem_to_core hload)
      (by unfold LibsignalCliCoreNoMlKemNoMainLoaded; sep_cancel)
  have hw_ctx : ctx ⊢ WireLoadedCtx pl := noMlKem_to_wire hload
  have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm h64
  have hvarint_code := spqrFullLoadedCtx_to_varintSlow (noMlKem_to_spqrFull hload)
  have hslow := decodeVarintSlowOk_of_atom hpwire hvarint_code
    hfull.protocolFull.sym_spqr_varint_slow hfull.protocolFull.ven_spqr_varint_slow
  exact ⟨kem_public_key_length_sym_ok hfull.protocolFull.core hp_core,
    fun sretPtr strPtr dqStr str =>
      service_id_parse_sym_ok sretPtr strPtr dqStr str hfull.protocolFull.core hpwire hp_core,
    hpwire, hslow⟩

/-- `onExit`-polymorphic specialization of `cliExtMal_of_nonProtocolNoMlKem` to
`m = cliMkMallocngGib2OnExit onExit ...`. -/
theorem cliExtMal_gib2_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {sp0 : BitVec 64} {i : Inputs} {phnum : Nat} {γ : GName}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hp_core : ctx ⊢ ProtocolCoreCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cliExtMal_of_nonProtocolNoMlKem hpl.full hrt hwire
    (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ) hload hp_core hm
    (by dsimp [cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame,
        VerifiedLibraries.Mallocng.mkMallocngIfaceGib2,
        cliMuslAllocDepsGib2, VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt]; decide)

/-- Discharges `hext_mal` (`kem_public_key_length`, `service_id_parse`, `ProtocolExtWire`, and
`decode_varint_slow`) from `CliNonProtocolLoaded` and `ProtocolCoreCtx` for any `m` with
`64 ≤ m.reallocStackNeed`. -/
theorem cliExtMal_of_nonProtocol {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (m : MallocngIface onExit pl)
    (hload : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hp_core : ctx ⊢ ProtocolCoreCtx pl)
    (hm : ctx ⊢ m.Ctx) (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cliExtMal_of_nonProtocolNoMlKem hfull hrt hwire m (nonProtocol_to_noMlKem hload) hp_core hm h64

/-- Specialization of `cliExtMal_of_nonProtocol` to `m = cliMkMallocngGib2 ...`. -/
theorem cliExtMal_gib2_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {sp0 : BitVec 64} {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hp_core : ctx ⊢ ProtocolCoreCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cliExtMal_gib2_of_nonProtocolNoMlKem hpl hrt hwire (nonProtocol_to_noMlKem hload) hp_core hm

/-- Discharges `hext_mal` (`kem_public_key_length`, `service_id_parse`, `ProtocolExtWire`, and
`decode_varint_slow`) from `LibsignalCliStaticLoaded` for any `m` with `64 ≤ m.reallocStackNeed`. -/
theorem cliExtMal_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (m : MallocngIface onExit pl)
    (hload : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ m.Ctx) (h64 : 64 ≤ m.reallocStackNeed) :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cliExtMal_of_nonProtocol hfull hrt hwire m
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    hm h64

/-- Specialization of `cliExtMal_holds` to `m = cliMkMallocngGib2 ...` (`64 ≤ 4960` automatic). -/
theorem cliExtMal_gib2_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {sp0 : BitVec 64} {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec ∧
    (∀ sretPtr strPtr dqStr str,
      AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)) ∧
    ProtocolExtWire onExit pl ctx m ∧
    (∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))) :=
  cliExtMal_gib2_of_nonProtocol hpl hrt hwire
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    (protocolFullLoadedCtx_to_core (libsignalCliStaticLoaded_to_protocolFull hload))
    hm

/-! ## 3. `CliMainStartupCtx` Projections, Hardware AES Init, & `aes_256_cbc_decrypt` -/

theorem mainCtx_to_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {LoadedCtx ExtraCtx Target : SepProp}
    {sp0 phdrAddr entryAddr tp : BitVec 64}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hload : LoadedCtx ⊢ Target) :
    CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢ Target :=
  Entails.trans (by unfold CliMainStartupCtx; sep_cancel) hload

theorem mainCtx_to_static {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {LoadedCtx : SepProp}
    {phdrAddr tdataVaddr sp0 entryAddr tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
  mainCtx_to_loaded hload

theorem mainCtx_to_excuse {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {LoadedCtx : SepProp}
    {sp0 phdrAddr entryAddr tp : BitVec 64} {i : Inputs} {phnum : Nat}
    {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      SampleNttExcuseCtx onExit pl := by
  unfold CliMainStartupCtx; sep_cancel

theorem mainCtx_to_mCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp}
    {sp0 phdrAddr entryAddr tp : BitVec 64} {i : Inputs} {phnum : Nat}
    {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢ m.Ctx := by
  unfold CliMainStartupCtx; sep_cancel

theorem mainCtx_to_maxLogOff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ExtraLoaded : SepProp}
    {sp0 phdrAddr entryAddr tp : BitVec 64} {i : Inputs} {phnum : Nat}
    {lseFlag : BitVec 8} {featWord : BitVec 64} :
    CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢
      MaxLogOffCtx pl := by
  unfold CliMainStartupCtx; sep_cancel

theorem cli_lookupAuxv_hwcap (i : Inputs) (phdrAddr entryAddr : BitVec 64) (phnum : Nat) :
    lookupAuxvFirst (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr) 16#64 =
      0x2319fb#64 := rfl

/-- `onExit`-polymorphic hardware AES lazy initialization (`AT_HWCAP = 0x2319fb#64`) in
`CliMainStartupCtx` over arbitrary `ExtraCtx` and `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_features_aes_init_inner_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    {i : Inputs} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) mainCtx
      (featuresAesInitInnerHwSpec pl 0xff#8) := by
  intro m mainCtx
  have hstatic := mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx)
    (sp0 := sp0) (i := i) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcore := noMlKem_to_core hstatic
  have hsym_ctx : mainCtx ⊢ CryptoSymLoadedCtx pl := noMlKem_to_cryptoSym hstatic
  have haes_ctx : mainCtx ⊢ AesLoadedCtx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hcode_hw : mainCtx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl :=
    Entails.trans haes_ctx (by unfold AesLoadedCtx; sep_cancel)
  have hcode_init : mainCtx ⊢ CodeAtomLoaded
      rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx AesCbcHwCtx; sep_cancel)
  let auxvPtr := execveAuxvPtr sp0 (cliInputs0 i)
  let pairs := transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr
  have hget_ctx : mainCtx ⊢ CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl := by
    refine Entails.trans (Entails.of_eq (pers_dup mainCtx)) ?_
    refine sepConj_mono ?_ ?_
    · exact Entails.trans hcore (by unfold LibsignalCliCoreNoMlKemNoMainLoaded; sep_cancel)
    · exact Entails.trans hcore (by unfold LibsignalCliCoreNoMlKemNoMainLoaded MuslAllocDepsCtx; sep_cancel)
  have hget : AbiCallOk onExit (pl.symAddr "getauxval") mainCtx
      (VerifiedLibraries.MuslRust.getauxvalSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) :=
    AbiCallOk.mono_ctx hget_ctx
      (getauxval_sym_ok auxvPtr .discarded .discarded pairs
        hpl.full.extra.sym_getauxval hpl.cliAll.sym_errno_alias hpl.full.extra.ven_getauxval_errno)
  have hhw_raw : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) mainCtx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) := by
    rw [hpl.full.cryptoFull.sym.aes.sym_hwcap]
    exact getauxval_hwcap_atom_ok hcode_hw hpl.full.cryptoFull.sym.aes.ven_hwcap_getauxval hget
  have hm_auxv : mainCtx ⊢
      ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) := by
    have hm : mainCtx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 := by
      refine Entails.trans (mainCtx_to_mCtx (m := m)) ?_
      dsimp only [m, cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame,
        VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]
      unfold MallocngCodeRodataCtx; sep_cancel
    refine Entails.trans hm ?_
    unfold MallocngLibcAuxvCtx LibcPostInitCtx
    refine pure_sepConj_elim_left fun ⟨htags, _, hbnd, _, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨htags, hbnd⟩ (by sep_cancel)
  have hhw_callee : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) mainCtx
      (hwcapCalleeSpec 0x2319fb#64 32 ErrnoOwn ErrnoOwn) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [hwcapCalleeSpec]
    have hpre : (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ ErrnoOwn) ⊢
        (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
          (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs).pre rb) := by
      dsimp only [getauxvalHwcapSpec]
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup mainCtx))
        (sepConj_mono_right mainCtx hm_auxv))) ?_
      sep_perm
    refine Reaches.conseq hpre (fun _ => ?_) (hhw_raw rb 32 hsp (Nat.le_refl 32))
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    dsimp only [getauxvalHwcapSpec]
    rw [cli_lookupAuxv_hwcap i phdrAddr entryAddr phnum]
    sep_cancel
  exact features_aes_init_inner_sym_ok 0xff#8 0x2319fb#64 32 ErrnoOwn ErrnoOwn
    hpl.full.cryptoFull.sym.aesCbc.sym_features_aes_init_inner hcode_init
    hpl.full.cryptoFull.sym.aesCbc.ven_init_inner hhw_callee

/-- Zero-`MuslRustLeavesPlacement` hardware AES lazy initialization (`AT_HWCAP = 0x2319fb#64`) in
`CliMainStartupCtx` over arbitrary `ExtraCtx` and `CliNonProtocolLoaded`. -/
theorem cli_features_aes_init_inner_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) mainCtx
      (featuresAesInitInnerHwSpec pl 0xff#8) :=
  cli_features_aes_init_inner_of_nonProtocolNoMlKem hpl (nonProtocol_to_noMlKem hload)

/-- Zero-`MuslRustLeavesPlacement` hardware AES lazy initialization (`AT_HWCAP = 0x2319fb#64`) in
`CliMainStartupCtx` at `m = cliMkMallocngGib2 ...`. -/
theorem cli_features_aes_init_inner_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) mainCtx
      (featuresAesInitInnerHwSpec pl 0xff#8) :=
  cli_features_aes_init_inner_of_nonProtocol hpl
    (libsignalCliStaticLoaded_to_nonProtocol hload)

/-- `onExit`-polymorphic `CliExtProtocol.aes256_cbc_decrypt_ok` over arbitrary `ExtraCtx` and
`CliNonProtocolNoMlKemLoaded`. -/
theorem cli_aes256_cbc_decrypt_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    {i : Inputs} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hrust_alloc_zeroed_uninit :
      let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) mainCtx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) mainCtx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI
        ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed cliProtocolOps.callStack) := by
  intro m mainCtx
  have hstatic := mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx)
    (sp0 := sp0) (i := i) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcore := noMlKem_to_core hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hcore (by unfold LibsignalCliCoreNoMlKemNoMainLoaded; sep_cancel)
  have hsym_ctx : mainCtx ⊢ CryptoSymLoadedCtx pl := noMlKem_to_cryptoSym hstatic
  have hcbc_ctx : mainCtx ⊢ AesCbcHwCtx pl :=
    Entails.trans hsym_ctx (by unfold CryptoSymLoadedCtx; sep_cancel)
  have hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") mainCtx (memcpyUninitSpec dq srcBs) := fun dq srcBs =>
    AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hpl.full.cliAll.hrm.sym_memcpy)
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) mainCtx
      (freeBlockBudgetSpec m.Heap m.Block ptr ct.length p s m.freeStackNeed) :=
    fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx (mainCtx_to_mCtx (m := m))
  have hinit := cli_features_aes_init_inner_of_nonProtocolNoMlKem (onExit := onExit)
    (ExtraCtx := ExtraCtx) (sp0 := sp0) (tp := tp) (i := i)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hplCbc := hpl.full.cryptoFull.sym.aesCbc
  have hatom := aes_256_cbc_decrypt_uninit_atom_ok hplCbc hcbc_ctx
    m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa cliCallocStack m.freeStackNeed
    hmemcpy hshim (hrust_alloc_zeroed_uninit pa sa) hdealloc hinit
  rw [← hplCbc.sym_aes_cbc_decrypt] at hatom
  refine AbiCallOk.conseq ?_
    (fun _ => by dsimp only [aes256CbcDecryptSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aes256CbcDecryptSpec]; exact Entails.rfl) hatom
  dsimp only [aes256CbcDecryptSpec, cliCallocStack, cliProtocolOps]
  have hf := m.freeStackNeed_le
  simp only [Nat.max_def]
  repeat' (first | omega | split)

/-- Discharges `CliExtProtocol.aes256_cbc_decrypt_ok` over arbitrary `ExtraCtx` and
`CliNonProtocolLoaded`. -/
theorem cli_aes256_cbc_decrypt_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hrust_alloc_zeroed_uninit :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) mainCtx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) mainCtx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI
        ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed cliProtocolOps.callStack) :=
  cli_aes256_cbc_decrypt_of_nonProtocolNoMlKem hpl hrt (nonProtocol_to_noMlKem hload)
    hrust_alloc_zeroed_uninit sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa

/-- Discharges `CliExtProtocol.aes256_cbc_decrypt_ok` from `hrust_alloc_zeroed_uninit` and
`cli_features_aes_init_inner_ok` with zero `MuslRustLeavesPlacement`. -/
theorem cli_aes256_cbc_decrypt_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hrust_alloc_zeroed_uninit :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) mainCtx
        (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac)
    (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) mainCtx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI
        ct ckey iv MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed cliProtocolOps.callStack) :=
  cli_aes256_cbc_decrypt_of_nonProtocol hpl hrt
    (libsignalCliStaticLoaded_to_nonProtocol hload)
    hrust_alloc_zeroed_uninit sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa

/-! ## 4. Supplementary `Runtime` `format_inner` & `<u8 as Display>::fmt` Placement / Context -/

/-- Static placement equalities for `RuntimeAtoms`'s `format_inner` and `<u8 as Display>::fmt`
(all discharged automatically by `decide` on `libsignalCliBinPl`). -/
structure CliRuntimeFmtPlacement (pl : LinkPlacement) : Prop where
  sym_format_inner :
    pl.symAddr "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id := by decide
  sym_display_u8 :
    pl.symAddr "_RNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmt" =
      pl.atomAddr LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom.id := by decide
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl

/-- The 6 carved `RuntimeAtoms` / `CliAtoms` code/`.data.rel.ro` atoms used by
`alloc::fmt::format::format_inner`, `<u8 as Display>::fmt`, and `Cli` `handshake`'s `<String as Write>::write_str`
not yet listed in `LibsignalCliExtraLoaded` / `CliHandshakeCodeCtx`. -/
@[expose] def CliRuntimeFmtCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl

instance instSepPersistentCliRuntimeFmtCtx (pl : LinkPlacement) :
    SepPersistent (CliRuntimeFmtCtx pl) := by
  unfold CliRuntimeFmtCtx; infer_instance

end LibsignalBinary.Proofs.Cli.LinkExtProtocol1
