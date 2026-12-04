/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# `libsignal_cli` Parse Models, Memory Layouts, Placement, & External Deps (`Cli.ParseDefs`)

Defines the pure byte-level models (`ofLe32`, `readU32LE`, `splitId`, `splitSigned`, `normDjbKey`,
`normKyberKey`, `decimalBytes`, `pathBytes`, `addressTextBytes`, `parseDeviceIdBytes`,
`parseCliAddress`, `kemPublicKeyDecode`), AArch64 memory representation predicates, static
placement (`CliParsePlacement`), persistent code/`.rodata` context (`CliParseLoadedCtx`), and
external callee contracts (`CliParseExtDeps`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  fdCredit fsEntries
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  memrchrSym rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure SignedPreKeyRecord KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustBoxSliceOwn RustVecU8Own ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  ResultNeg2AnyErrOwn ResultNeg2Own ServiceIdAt ProtocolAddressOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (readFileMissingSpec readFileExistingSpec)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom
  cst16_off0Atom
  cst16_off20Atom
  cst16_off30Atom
  lanon_003f00a79e91920624d59726495b7b90_5Atom
  lanon_003f00a79e91920624d59726495b7b90_6Atom
  lanon_003f00a79e91920624d59726495b7b90_7Atom
  lanon_003f00a79e91920624d59726495b7b90_8Atom
  lanon_003f00a79e91920624d59726495b7b90_9Atom
  lanon_003f00a79e91920624d59726495b7b90_10Atom
  lanon_003f00a79e91920624d59726495b7b90_64Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
  libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
  rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
)

/-! ## 1. Pure Bundle-Parsing & Path/Address Formatting Models -/

/-- 32-bit unsigned integer assembled from little-endian bytes `b0 b1 b2 b3`
(definitionally identical to `Cli.Spec.ofLe32`). -/
@[expose] def ofLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 := b3 ++ b2 ++ b1 ++ b0

/-- 4-byte little-endian `u32` parser (`registration-id`, definitionally identical to
`Cli.Spec.readU32LE`). -/
@[expose] def readU32LE : List (BitVec 8) → Option (BitVec 32)
  | [b0, b1, b2, b3] => some (ofLe32 b0 b1 b2 b3)
  | _ => none

/-- Pure model of `split_id(file)`: splits a 4-byte little-endian `u32` ID from the remaining slice
(definitionally identical to `Cli.Spec.splitId`). -/
@[expose] def splitId : List (BitVec 8) → Option (BitVec 32 × List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: rest => some (ofLe32 b0 b1 b2 b3, rest)
  | _ => none

/-- Pure model of `split_signed(file)`: splits a 4-byte ID, key slice, and 64-byte trailing
signature (definitionally identical to `Cli.Spec.splitSigned`). -/
@[expose] def splitSigned (file : List (BitVec 8)) :
    Option (BitVec 32 × List (BitVec 8) × List (BitVec 8)) :=
  match splitId file with
  | none => none
  | some (id, rest) =>
    if 64 ≤ rest.length then some (id, rest.take (rest.length - 64), rest.drop (rest.length - 64))
    else none

/-- Normalizes a serialized Curve25519 public key (`0x05 :: rest` with `32 ≤ rest.length`,
definitionally identical to `Cli.Spec.normDjbKey`). -/
@[expose] def normDjbKey : List (BitVec 8) → Option (List (BitVec 8))
  | b :: rest => if b = 5#8 ∧ 32 ≤ rest.length then some (5#8 :: rest.take 32) else none
  | [] => none

/-- Normalizes a serialized Kyber-1024 public key (`0x08 :: rest` with `rest.length = 1568`,
definitionally identical to `Cli.Spec.normKyberKey`). -/
@[expose] def normKyberKey : List (BitVec 8) → Option (List (BitVec 8))
  | b :: rest => if b = 8#8 ∧ rest.length = 1568 then some (8#8 :: rest) else none
  | [] => none

/-- Pure model of `<kem::Key<Public>>::deserialize` (`cli` instance, `key_length = 1568`):
returns the 1568-byte raw key payload on `0x08 :: rest` with `rest.length = 1568`, or the exact
`SignalProtocolError` tag (`NoKeyTypeIdentifier`, `BadKeyType`, `BadKeyLength`). -/
@[expose] def kemPublicKeyDecode (bs : List (BitVec 8)) :
    Except SignalProtocolError (List (BitVec 8)) :=
  match bs with
  | [] => .error .noKeyTypeIdentifier
  | b :: rest =>
    if b = 8#8 then
      if bs.length = 1569 then .ok rest
      else .error (.badKeyLength bs.length)
    else .error (.badKeyType b)

theorem kemPublicKeyDecode_normKyberKey (bs : List (BitVec 8)) :
    (match kemPublicKeyDecode bs with
     | .ok raw => some (8#8 :: raw)
     | .error _ => none) = normKyberKey bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    dsimp only [kemPublicKeyDecode, normKyberKey]
    by_cases hb : b = 8#8
    · subst hb
      by_cases hl : rest.length = 1568
      · simp [hl]
      · simp [hl]
    · simp [hb]

/-- Pure ASCII decimal encoding produced by `libsignal_cli::stores::decimal(n: u32) -> String`. -/
@[expose] def decimalBytes (n : Nat) : List (BitVec 8) :=
  if n ≤ 9 then
    [0x30#8 ||| BitVec.ofNat 8 n]
  else
    decimalBytes (n / 10) ++ [0x30#8 ||| BitVec.ofNat 8 (n % 10)]
termination_by n
decreasing_by omega

theorem decimalBytes_le_nine {n : Nat} (h : n ≤ 9) :
    decimalBytes n = [0x30#8 ||| BitVec.ofNat 8 n] := by
  rw [decimalBytes]; simp [h]

theorem decimalBytes_gt_nine {n : Nat} (h : 9 < n) :
    decimalBytes n = decimalBytes (n / 10) ++ [0x30#8 ||| BitVec.ofNat 8 (n % 10)] := by
  rw [decimalBytes]; simp [show ¬ n ≤ 9 by omega]

theorem decimalBytes_length_pos (n : Nat) : 1 ≤ (decimalBytes n).length := by
  by_cases h : n ≤ 9
  · rw [decimalBytes_le_nine h]; simp
  · rw [decimalBytes_gt_nine (by omega)]; simp

theorem decimalBytes_length_le_of_lt_pow10 :
    ∀ (k n : Nat), n < 10 ^ (k + 1) → (decimalBytes n).length ≤ k + 1
  | 0, n, hlt => by
    rw [decimalBytes_le_nine (by omega)]; simp
  | k + 1, n, hlt => by
    by_cases h9 : n ≤ 9
    · rw [decimalBytes_le_nine h9]; simp
    · rw [decimalBytes_gt_nine (by omega), List.length_append]
      have hdiv : n / 10 < 10 ^ (k + 1) := by
        rw [Nat.pow_succ] at hlt; omega
      have ih := decimalBytes_length_le_of_lt_pow10 k (n / 10) hdiv
      simp; omega

theorem decimalBytes_u32_length_le_ten {n : Nat} (h : n < 2 ^ 32) :
    (decimalBytes n).length ≤ 10 :=
  decimalBytes_length_le_of_lt_pow10 9 n (by omega)

theorem decimalBytes_u8_length_le_three {n : Nat} (h : n < 256) :
    (decimalBytes n).length ≤ 3 :=
  decimalBytes_length_le_of_lt_pow10 2 n (by omega)

private theorem ascii_digit_ne_zero {d : Nat} (hd : d ≤ 9) :
    (0x30#8 ||| BitVec.ofNat 8 d) ≠ 0#8 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

theorem decimalBytes_no_nul (n : Nat) : 0#8 ∉ decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m ≤ 9
    · rw [decimalBytes_le_nine hm]
      simp [ (ascii_digit_ne_zero hm).symm ]
    · rw [decimalBytes_gt_nine (by omega), List.mem_append, List.mem_singleton]
      rintro (h1 | h2)
      · exact ih (m / 10) (by omega) h1
      · exact ascii_digit_ne_zero (by omega) h2.symm

/-- Pure path concatenation `format!("{dir}/{name}")` (`stores::path`). -/
@[expose] def pathBytes (dir name : List (BitVec 8)) : List (BitVec 8) :=
  dir ++ [0x2f#8] ++ name

/-- Pure address formatting `format!("{}.{}", addr.name(), u8::from(addr.device_id()))`
(`stores::address_text`). -/
@[expose] def addressTextBytes (name : List (BitVec 8)) (devId : BitVec 8) : List (BitVec 8) :=
  name ++ [0x2e#8] ++ decimalBytes devId.toNat

/-- Accumulator loop of `u8::from_str_radix(digits, 10)` checking `acc < 256` at each step. -/
@[expose] def parseDecimalU8Digits : Nat → List (BitVec 8) → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    let d := b - 0x30#8
    if 9 < d.toNat then none
    else
      let acc' := acc * 10 + d.toNat
      if 256 ≤ acc' then none
      else parseDecimalU8Digits acc' rest

/-- Pure model of the `DeviceId` (`1..=127`) parser in `libsignal_cli::address`. -/
@[expose] def parseDeviceIdBytes (bs : List (BitVec 8)) : Option (BitVec 8) :=
  match bs with
  | [] => none
  | [0x2b#8] => none
  | [0x2d#8] => none
  | b0 :: rest =>
    let digits := if b0 = 0x2b#8 then rest else bs
    match digits with
    | [] => none
    | _ :: _ =>
      match parseDecimalU8Digits 0 digits with
      | none => none
      | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none

/-- Pure model of `libsignal_cli::address(s: &str) -> Option<ProtocolAddress>`: splits on the last
`'.'` (`0x2e`), validates `ServiceId::parse_from_service_id_string(prefix)` and
`parseDeviceIdBytes(suffix)`, and returns `(prefix, device_id)`. -/
@[expose] def parseCliAddress
    (uuidParse : List (BitVec 8) → Option (List.Vector (BitVec 8) 16))
    (bs : List (BitVec 8)) : Option (List (BitVec 8) × BitVec 8) :=
  match VerifiedLibraries.RustStd.Pure.findLastByte bs 0x2e#8 with
  | none => none
  | some idx =>
    match serviceIdParse uuidParse (bs.take idx) with
    | none => none
    | some _ =>
      match parseDeviceIdBytes (bs.drop (idx + 1)) with
      | none => none
      | some devId => some (bs.take idx, devId)

/-! ## 2. Mangled External & Intra-Crate Symbols -/

/-- Mangled symbol for `<RawVec<(String, Vec<u8>)>>::grow_one` in `libsignal_cli`. -/
@[expose] def growOneDirEntrySym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cli"

/-- Mangled symbol for `<kem::Public as KeyKind>::key_length` in `libsignal_protocol`. -/
@[expose] def kemPublicKeyLengthSym : String :=
  "_RNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_length"

/-- Mangled symbol for `ServiceId::parse_from_service_id_string` in `libsignal_core`. -/
@[expose] def serviceIdParseSym : String :=
  "_RNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_string"

/-! ## 3. AArch64 Memory Representation Predicates for `Parse` & `Stores` -/

/-- Active 25-byte prefix of `ProtocolAddress` (`name: String @ +0..+24`,
`device_id: DeviceId(NonZeroU8) @ +24`). Borrowed `&ProtocolAddress` readers (`address_text` and
all `Stores` methods) touch only these 25 bytes, leaving `+25..+32` framed. -/
@[expose] def CliAddressRef (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) : SepProp :=
  ⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block ptr dq nameBytes ∗
  ptsToU8 (ptr + 24#64) dq devId

/-- Full 32-byte `ProtocolAddress` ownership (`CliAddressRef` + 7-byte trailing padding). -/
@[expose] def CliAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
    RustVecU8Own block ptr dq nameBytes ∗
    ptsToU8 (ptr + 24#64) dq devId ∗
    ptsTo (ptr + 25#64) dq pad7

/-- 32-byte `Option<ProtocolAddress>` returned by `libsignal_cli::address` (`None` stores
`vecNoneNicheWord` `-1` at `+0x00`). -/
@[expose] def CliOptAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option (List (BitVec 8) × BitVec 8)) : SepProp :=
  match opt with
  | some (nameBytes, devId) => CliAddressOwn block ptr dq nameBytes devId
  | none =>
    ∃ₛ tail24 : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ tail24.length = 24⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail24

theorem cliAddressOwn_to_ref (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    CliAddressOwn block ptr dq nameBytes devId ⊢
      ∃ₛ pad7 : List (BitVec 8),
        ⌜pad7.length = 7⌝ ∗
        CliAddressRef block ptr dq nameBytes devId ∗
        ptsTo (ptr + 25#64) dq pad7 := by
  unfold CliAddressOwn CliAddressRef
  apply Carbon.sepExists_elim; intro pad7
  apply Carbon.pure_sepConj_elim_left; rintro ⟨hbnd, hlen⟩
  refine Entails.trans ?_
    (Carbon.sepExists_intro (fun p => ⌜p.length = 7⌝ ∗
      (⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block ptr dq nameBytes ∗
        ptsToU8 (ptr + 24#64) dq devId) ∗ ptsTo (ptr + 25#64) dq p) pad7)
  exact Carbon.pure_sepConj_intro_left hlen
    (Carbon.sepConj_mono_left _ (Carbon.pure_sepConj_intro_left hbnd Entails.rfl) |>.trans
      (by sep_perm))

/-- `88`-byte `SignedPreKeyRecordStructure` / `SignedPreKeyRecord` / `KyberPreKeyRecord`
(`public_key: Vec<u8> @ +0x00`, `private_key: Vec<u8> @ +0x18`, `signature: Vec<u8> @ +0x30`,
`timestamp: u64 @ +0x48`, `id: u32 @ +0x50`, `4` B pad `+0x54..+0x58`). -/
@[expose] def SignedPreKeyRecordStructureOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (rec : SignedPreKeyRecordStructure) : SepProp :=
  ∃ₛ pad4 : List (BitVec 8),
    ⌜ptr.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
    RustVecU8Own block ptr dq rec.publicKey ∗
    RustVecU8Own block (ptr + 24#64) dq rec.privateKey ∗
    RustVecU8Own block (ptr + 48#64) dq rec.signature ∗
    ptsToU64 (ptr + 72#64) dq rec.timestamp ∗
    ptsToU32 (ptr + 80#64) dq rec.id ∗
    ptsTo (ptr + 84#64) dq pad4

/-- `88`-byte `Result<SignedPreKeyRecordStructure, prost::DecodeError>` (`Err` stores niche `-1` at
`+0x00`, `Box<Inner>` pointer at `+0x08`, and `72` B tail at `+0x10..+0x58`, with at most `1` stack
frame pushed by `SignedPreKeyRecordStructure::decode`). -/
@[expose] def SignedPreKeyDecodeResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option SignedPreKeyRecordStructure) : SepProp :=
  match opt with
  | some rec => SignedPreKeyRecordStructureOwn block sretPtr .full rec
  | none =>
    ∃ₛ errPtr : BitVec 64, ∃ₛ tail72 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full errPtr ∗
      ptsTo (sretPtr + 16#64) .full tail72 ∗
      ProstDecodeErrorBoxOwn block 4 errPtr

/-- `88`-byte `Result<KyberPreKeyRecord, SignalProtocolError>` (and `SignedPreKeyRecord` twin):
`Ok` is `SignedPreKeyRecordStructureOwn`; `Err` writes niche `-1` at `+0x00`, `SPE` at `+0x08..+0x38`,
and `32` B tail at `+0x38..+0x58`. -/
@[expose] def KyberPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError KyberPreKeyRecord) : SepProp :=
  match res with
  | .ok rec => SignedPreKeyRecordStructureOwn block sretPtr dq rec.signedPreKey
  | .error err =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 56#64) dq tail32

/-- `88`-byte `Result<SignedPreKeyRecord, SignalProtocolError>` (`SignedPreKeyFiles`). -/
@[expose] def SignedPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError SignedPreKeyRecord) : SepProp :=
  match res with
  | .ok rec => SignedPreKeyRecordStructureOwn block sretPtr dq rec.signedPreKey
  | .error err =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 56#64) dq tail32

/-- `48`-byte `Result<(u32, &[u8]), SignalProtocolError>` returned by `public::split_id` on input
slice `(filePtr, fileBs)`:
- `Ok(id, rest)`: `-2` at `+0x00`, `id: u32` at `+0x08`, `4` B pad at `+0x0c`,
  `filePtr + 4` at `+0x10`, `rest.length` at `+0x18`, `16` B tail at `+0x20..+0x30`;
- `Err`: `SignalProtocolErrorAnyOwn` (`InvalidArgument` with `"malformed file"`). -/
@[expose] def SplitIdResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr filePtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  match splitId fileBs with
  | some (id, rest) =>
    ∃ₛ pad4 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU32 (sretPtr + 8#64) .full id ∗
      ptsTo (sretPtr + 12#64) .full pad4 ∗
      ptsToU64 (sretPtr + 16#64) .full (filePtr + 4#64) ∗
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
      ptsTo (sretPtr + 32#64) .full tail16
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Result<(u32, &[u8], &[u8]), SignalProtocolError>` returned by `public::split_signed`
on input slice `(filePtr, fileBs)`:
- `Ok(id, keyBs, sigBs)`: `-2` at `+0x00`, `keyPtr = filePtr + 4` at `+0x08`,
  `keyBs.length` at `+0x10`, `id: u32` at `+0x18`, `4` B pad at `+0x1c`,
  `sigPtr = filePtr + 4 + keyBs.length` at `+0x20`, `64#64` at `+0x28`;
- `Err`: `SignalProtocolErrorAnyOwn`. -/
@[expose] def SplitSignedResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr filePtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  match splitSigned fileBs with
  | some (id, keyBs, _sigBs) =>
    ∃ₛ pad4 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU64 (sretPtr + 8#64) .full (filePtr + 4#64) ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 keyBs.length) ∗
      ptsToU32 (sretPtr + 24#64) .full id ∗
      ptsTo (sretPtr + 28#64) .full pad4 ∗
      ptsToU64 (sretPtr + 32#64) .full (filePtr + 4#64 + BitVec.ofNat 64 keyBs.length) ∗
      ptsToU64 (sretPtr + 40#64) .full 64#64
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `17`-byte `Option<ServiceId>` output of `ServiceId::parse_from_service_id_string`
(matching `Protocol.CoreKeysAddr.ServiceIdOptOwn` 1-to-1). -/
@[expose] def ServiceIdOptOwn (sretPtr : BitVec 64) (dq : Dfrac)
    (opt : Option (Bool × List.Vector (BitVec 8) 16)) : SepProp :=
  match opt with
  | some sid => ServiceIdAt sretPtr dq sid
  | none =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsTo sretPtr dq (2#8 :: tail16)

/-- `AbiSpec` for `<kem::Public as KeyKind>::key_length() -> 1568`
(matching `Protocol.CoreKeysAddr.kemPublicKeyLengthSpec` 1-to-1). -/
@[expose] def kemPublicKeyLengthSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 1568#64⌝

theorem kemPublicKeyLengthSpec_frameX16 : kemPublicKeyLengthSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kemPublicKeyLengthSpec_frameX30 : kemPublicKeyLengthSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `AbiSpec` for `ServiceId::parse_from_service_id_string`
(matching `Protocol.CoreKeysAddr.serviceIdParseSpec` 1-to-1). -/
@[expose] def serviceIdParseSpec (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (str : List (BitVec 8)) : AbiSpec where
  stackNeed := 1104
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 str.length ∧
      str.length < 2 ^ 63 ∧ sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 17 ∗ ptsTo strPtr dqStr str
  post := fun _ _ =>
    ServiceIdOptOwn sretPtr .full (serviceIdParse uuidTryParse str) ∗ ptsTo strPtr dqStr str

theorem serviceIdParseSpec_frameX16 (sretPtr strPtr : BitVec 64) (dq : Dfrac)
    (str : List (BitVec 8)) : (serviceIdParseSpec sretPtr strPtr dq str).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem serviceIdParseSpec_frameX30 (sretPtr strPtr : BitVec 64) (dq : Dfrac)
    (str : List (BitVec 8)) : (serviceIdParseSpec sretPtr strPtr dq str).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. Static Placement (`CliParsePlacement`), Loaded Context (`CliParseLoadedCtx`), & ExtDeps -/

/-- Static symbol-to-atom and veneer-absence placement invariants for `Cli/Parse*.lean` (every field
defaults to `:= by decide` / `:= by exact {}` / `:= by intro _ _; rfl`). -/
structure CliParsePlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl := by exact {}
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl
  sym_memcpy :
    pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memrchr :
    pl.symAddr memrchrSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id := by decide
  sym_grow_one_dir_entry :
    pl.symAddr growOneDirEntrySym =
      pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom.id := by decide
  sym_read_file :
    pl.symAddr readFileSym =
      pl.atomAddr LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom.id := by decide

/-- Persistent code and `.rodata` atoms required by `Cli/Parse*.lean` (every `Cli` atom is directly
carved in `libsignalCliBinStaticConfig.entries`). -/
@[expose] def CliParseLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded cst16_off0Atom pl ∗
  RODataAtomLoaded cst16_off20Atom pl ∗
  RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst4_offcAtom pl

set_option synthInstance.maxSize 512 in
instance instSepPersistentCliParseLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliParseLoadedCtx pl) := by
  unfold CliParseLoadedCtx
  infer_instance

/-- External `Runtime` / `Wire` / `Spqr` / `Protocol` / `Io` callee bundle for `Cli/Parse*.lean`. -/
structure CliParseExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  mallocCtx : ctx ⊢ m.Ctx
  wire : ProtocolExtWire onExit pl ctx m
  decode_varint_slow_ok : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))
  kem_pub_key_len_ok :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec
  service_id_parse_ok : ∀ sretPtr strPtr dqStr str,
    AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx
      (serviceIdParseSpec sretPtr strPtr dqStr str)
  read_file_missing_ok : ∀ sretPtr pathPtr dqFs dqPath entries pathBytes,
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath entries pathBytes)
  read_file_existing_ok : ∀ sretPtr pathPtr dqFs dqPath entries pathBytes content physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content physAvail slotsAvail)

end LibsignalBinary.Proofs.Cli.ParseDefs
