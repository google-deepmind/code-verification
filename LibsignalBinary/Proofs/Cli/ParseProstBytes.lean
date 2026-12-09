/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstBytes1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge

/-!
# `libsignal_cli` `prost::encoding::bytes::merge` Contract (`Cli.ParseProstBytes`)

Proves `cli_prost_bytes_merge_atom_ok` (`cliProstBytesMergeSpec`) for `cliBytesMergeAtom` (`228i`)
by single-atom clone transfer (`codeAtomLoaded_rebindAtoms`) from
`Spqr.ProtoVarintBytesMerge.prost_bytes_merge_of_code`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails Reaches
  ptsTo ptsToU64 sepExists sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono sepConj_mono_right
)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  reaches_pure_4th cli_do_reserve_fresh_atom_ok cli_do_reserve_grow_atom_ok
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstDecodeErr0Own cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  rebindPlAtoms codeAtomLoaded_rebindAtoms
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  cliBytesMergeAtom cliBytesMergeSubStack cliProstBytesMergeSpec even_ptr_or1_props
)

private def bytesPairs : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (LibsignalBinary.Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (LibsignalBinary.Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId,
     LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId),
    (LibsignalBinary.Generated.Spqr.str1_1_offa5eAtomId,
     LibsignalBinary.Generated.Cli.str1_1_off145AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_275AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_79AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_30AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_4AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_267AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_75AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_268AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_76AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_179AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_55AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_180AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_56AtomId),
    (LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_181AtomId,
     LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_57AtomId),
    (LibsignalBinary.Generated.Spqr.rNvXsZ_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_5Debug3fmtAtomId,
     LibsignalBinary.Generated.Cli.rNvXsZ_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_5Debug3fmtAtomId) ]

private def cliWtToSpqr : WireType → CryptoVerification.LibsignalSpqrV1.Proto.WireType
  | .varint => .varint
  | .sixtyFourBit => .SixtyFourBit
  | .lengthDelimited => .lengthDelimited
  | .startGroup => .startGroup
  | .endGroup => .endGroup
  | .thirtyTwoBit => .ThirtyTwoBit

private theorem cliWtToSpqr_u8 (wt : WireType) :
    (cliWtToSpqr wt).toU32.truncate 8 = BitVec.ofNat 8 wt.toNat := by
  cases wt <;> rfl

private theorem spqr_decodeVarintAux_eq_cli :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc bs with
       | .ok p => some p | .error _ => none) =
        CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs
  | 0, _, _, _, h, hlt => by omega
  | fuel + 1, idx, acc, [], _, _ => rfl
  | fuel + 1, idx, acc, b :: rest, hsum, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux
    by_cases h9 : idx = 9
    · subst h9; simp only [beq_self_eq_true, ↓reduceIte, show 7 * 9 = 63 from rfl]
      by_cases hb2 : b ≥ 0x02#8
      · have hle : 2 ≤ b.toNat := BitVec.le_def.mp hb2
        simp only [hb2, ↓reduceIte]; split <;> [simp [hle]; rfl]
      · have hlt : b.toNat < 2 := by
          have := mt BitVec.le_def.mpr hb2; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hb2, ↓reduceIte, show b.toNat ≤ 0x7f by omega, show ¬ (2 ≤ b.toNat) by omega,
          and_false]; rfl
    · have h9f : (idx == 9) = false := beq_false_of_ne h9
      simp only [h9f, Bool.false_eq_true, ↓reduceIte, show 7 * idx = idx * 7 from Nat.mul_comm 7 idx]
      by_cases hlt : b < 0x80#8
      · have hle : b.toNat ≤ 0x7f := by
          have := BitVec.lt_def.mp hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hle, ↓reduceIte, h9, false_and]; rfl
      · have hgt : ¬ (b.toNat ≤ 0x7f) := by
          have := mt BitVec.lt_def.mpr hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hgt, ↓reduceIte, h9]
        exact spqr_decodeVarintAux_eq_cli fuel (idx + 1) _ rest (by omega) (by omega)

private theorem spqr_mergeBytes_eq_cli (wt : WireType) (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes (cliWtToSpqr wt) bs with
     | .ok p => some p | .error _ => none) = mergeBytes wt bs := by
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; dsimp only [cliWtToSpqr]
    have hd := spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by omega)
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
      | .ok p => some p | .error _ => none) = decodeVarint bs at hd
    cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | error e =>
      rw [hsp] at hd
      rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_decode_err hsp]
      simp [mergeBytes, ← hd]
    | ok p =>
      obtain ⟨len, rest⟩ := p; rw [hsp] at hd
      by_cases hlt : rest.length < len.toNat
      · rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_underflow hsp hlt]
        simp [mergeBytes, ← hd, hlt]
      · rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_ok hsp (by omega)]
        simp [mergeBytes, ← hd, hlt]
  · have hne : cliWtToSpqr wt ≠ .lengthDelimited := by cases wt <;> simp_all [cliWtToSpqr]
    rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_wt_ne bs hne]
    simp [mergeBytes, hwt]

private theorem inner0_wire_eq_proto (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] =
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    LibsignalBinary.Proofs.Wire.Prost.ProstStackBufOwn
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn
  simp

private theorem prostDecodeErrOwn_to_cli (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 ⊢
      CliProstDecodeErr0Own block boxPtr := by
  unfold LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => sepExists_elim fun sc => sepExists_elim fun es =>
    pure_sepConj_elim_left fun ⟨_, hkind, hes0, hsc0⟩ => ?_
  have hes_nil : es = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hsc_zero : sc = 0 := by omega
  subst hes_nil; subst hsc_zero; rw [inner0_wire_eq_proto]
  have hlen : LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] ⊢
      ⌜kb.length = 48⌝ ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] := by
    unfold LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    refine sepExists_elim fun sp => pure_sepConj_elim_left fun hb => ?_
    let body : BitVec 64 → SepProp := fun stackPtr =>
      ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
        boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗
      ptsToU64 boxPtr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
      ptsToU64 (boxPtr + 16#64) .full
        (BitVec.ofNat 64 ([] : List LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackEntry).length) ∗
      ptsTo (boxPtr + 24#64) .full kb ∗ block boxPtr 72 ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 stackPtr []
    exact pure_sepConj_intro_left hb.2.2.2.2
      (Entails.trans (pure_sepConj_intro_left hb Entails.rfl) (sepExists_intro body sp))
  exact Entails.trans hlen (pure_sepConj_elim_left fun h48 =>
    cliProstDecodeErr0Own_of_inner block boxPtr kb ⟨h48, hkind⟩)

private theorem cli_to_prostDecodeErrOwn (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢
      LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 := by
  refine Entails.trans (cliProstDecodeErr0Own_peek_nz block boxPtr) (pure_sepConj_elim_left fun hnz => ?_)
  unfold CliProstDecodeErr0Own LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => pure_sepConj_elim_left fun hkind => ?_
  let G : List (BitVec 8) → Nat → List LibsignalBinary.Proofs.Wire.Prost.ProstStackEntry → SepProp :=
    fun kb' sc es =>
      ⌜boxPtr ≠ 0#64 ∧ LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.ProstKindNonOwning kb' ∧
        es.length ≤ 0 ∧ sc ≤ 4 * es.length⌝ ∗
      LibsignalBinary.Proofs.Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kb' sc es
  rw [← inner0_wire_eq_proto]
  exact Entails.trans (pure_sepConj_intro_left ⟨hnz, hkind.2, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
    (Entails.trans (sepExists_intro (G kb 0) [])
      (Entails.trans (sepExists_intro (fun sc => sepExists (G kb sc)) 0)
        (sepExists_intro (fun kb' => sepExists fun sc => sepExists (G kb' sc)) kb)))

private def rebindMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (rebindPlAtoms pl bytesPairs) :=
  { m with
    malloc_ok := m.malloc_ok
    libc_malloc_impl_ok := m.libc_malloc_impl_ok
    realloc_null_ok := m.realloc_null_ok
    libc_realloc_null_ok := m.libc_realloc_null_ok
    realloc_ok := m.realloc_ok
    libc_realloc_ok := m.libc_realloc_ok
    free_ok := m.free_ok
    libc_free_ok := m.libc_free_ok }

set_option maxRecDepth 2048 in
/-- Top-level `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s
`prost::encoding::bytes::merge::<Vec<u8>, &[u8]>` (`cliBytesMergeAtom`, `228i`). -/
theorem cli_prost_bytes_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliBytesMergeAtom.id) ctx
      (cliProstBytesMergeSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail) := by
  let pl' := rebindPlAtoms pl bytesPairs
  let m' : MallocngIface onExit pl' := rebindMallocng m
  let asn := max 64 (max m.mallocStackNeed m.reallocStackNeed)
  have hm_le_asn : m.mallocStackNeed ≤ asn := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrm_le_asn : Nat.max 64 m.reallocStackNeed ≤ asn :=
    Nat.max_le.mpr ⟨le_max_left _ _, le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hcode : ctx ⊢ CodeAtomLoaded cliBytesMergeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hcode' : ctx ⊢ CodeAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bytesMergeAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindAtoms cliBytesMergeAtom
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bytesMergeAtom pl bytesPairs rfl rfl rfl rfl rfl)
  have hven : LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone pl'
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bytesMergeAtom.id
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bytesMergeOffs = true := by
    simp [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone,
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bytesMergeOffs, pl', rebindPlAtoms, hpl.no_veneers]
  obtain ⟨vtEmpty, fnDropEmpty, vtEven, fnDropEven,
      hvtE, hvtV, hfromE, hfromV, hdropE, hdropV⟩ := hext.wire.bytes_empty_and_even
  have hdeps : LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.BytesFromVecCodeDeps
      onExit pl' ctx m'.Heap m'.Block vtEmpty fnDropEmpty vtEven fnDropEven 48 (48 + m.freeStackNeed) :=
    { vt_empty_slot := hvtE
      vt_even_slot := hvtV
      from_empty_ok := fun vp bp sp =>
        AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEmptyCallSpec vtEmpty 48 vp bp sp .full)
          (Nat.le_refl _)
          (fun rb => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEmptyCallSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn]
            sep_perm)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEmptyCallSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.BytesValOwn]
            sep_perm)
          (hfromE vp bp sp .full)
      from_even_ok := fun vp bp sp len =>
        AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEvenCallSpec vtEven 48 vp bp sp len .full)
          (Nat.le_refl _)
          (fun rb => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEvenCallSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn]
            sep_perm)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.bytesFromVecEvenCallSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.VecU8HeaderOwn,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.BytesValOwn]
            sep_perm)
          (hfromV vp bp sp len .full)
      drop_empty_ok :=
        AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Protocol.DefsSpecsWire.emptyBytesDropCallSpec 48 0#64 1#64 0#64)
          (by dsimp only [LibsignalBinary.Proofs.Protocol.DefsSpecsWire.emptyBytesDropCallSpec,
            LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEmptySpec]; omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hdropE 0#64 1#64 0#64)
      drop_even_ok := fun bp cap pa sa =>
        AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Protocol.DefsSpecsWire.promotableEvenDropInlineCallSpec
            m.Heap m.Block (48 + m.freeStackNeed) (bp ||| 1#64) (bp + BitVec.ofNat 64 cap) cap 0 pa sa)
          (Nat.le_refl _)
          (fun rb => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEvenSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.promotableEvenDropInlineCallSpec]
            refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, heven, hne, h1, h63, hbd⟩ => ?_
            obtain ⟨hor1, hand⟩ := even_ptr_or1_props heven
            rw [hand, Nat.add_zero]
            exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hor1, hne, rfl, h1, h63, hbd⟩ Entails.rfl)
          (fun _ _ => by
            dsimp only [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEvenSpec,
              LibsignalBinary.Proofs.Protocol.DefsSpecsWire.promotableEvenDropInlineCallSpec]
            rw [Nat.add_zero]; exact Entails.rfl)
          (hdropV (bp ||| 1#64) (bp + BitVec.ofNat 64 cap) cap 0 pa sa) }
  have hdec : bs.length < 2 ^ 64 →
      AbiCallOk onExit (pl'.atomAddr LibsignalBinary.Proofs.Spqr.ProtoVarintBase.decodeVarintAtom.id) ctx
        (LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec m'.Heap m'.Block
          bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail
          (mallocPhysCost 72) (mallocSlotsCost 72) (160 + asn)) := fun hbs_lt => by
    refine AbiCallOk.conseq
      (spec := LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec
        m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed)
      (by dsimp only [LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec,
          LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec, asn]; omega)
      (fun _ => Entails.rfl) (fun _ rb' => ?_)
      (cli_prost_decode_varint_atom_ok m bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail hbs_lt hpl hctx hext)
    dsimp only [LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec,
      LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostDecodeVarintSpec]
    have hd := spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by omega)
    change (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
      | .ok p => some p | .error _ => none) = decodeVarint bs at hd
    cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | ok p => rw [hsp] at hd; rw [← hd]; exact Entails.rfl
    | error _ =>
      rw [hsp] at hd; rw [← hd]; dsimp only []
      refine pure_sepConj_elim_left fun hx0 =>
        Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 72))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 72))
      exact pure_sepConj_intro_left ⟨hx0, Nat.le_refl _, Nat.le_refl _⟩
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono (cli_to_prostDecodeErrOwn m.Block rb'.x1) Entails.rfl))))
  have hres_fresh : ∀ (oldP : BitVec 64) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl'.atomAddr LibsignalBinary.Proofs.Spqr.RawVecBase.spqrDoReserveAtom.id) ctx
        (VerifiedLibraries.RustStd.doReserveFreshSpec m'.Heap m'.Block vecPtr oldP 1 1 pa0 sa0 asn) :=
    fun oldP pa0 sa0 =>
      AbiCallOk.conseq
        (spec := VerifiedLibraries.RustStd.doReserveFreshSpec m.Heap m.Block vecPtr oldP 1 1 pa0 sa0 m.mallocStackNeed)
        (by dsimp only [VerifiedLibraries.RustStd.doReserveFreshSpec, asn]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (cli_do_reserve_fresh_atom_ok m vecPtr oldP 1 1 pa0 sa0 hpl hctx hext.runtimeCtx hext.mallocCtx)
  have hres_grow : ∀ (oldP : BitVec 64) (oldCap pa0 sa0 : Nat),
      AbiCallOk onExit (pl'.atomAddr LibsignalBinary.Proofs.Spqr.RawVecBase.spqrDoReserveAtom.id) ctx
        (VerifiedLibraries.RustStd.doReserveGrowSpec m'.Heap m'.Block vecPtr oldP 1 1 oldCap [] pa0 sa0 asn) :=
    fun oldP oldCap pa0 sa0 =>
      AbiCallOk.conseq
        (spec := VerifiedLibraries.RustStd.doReserveGrowSpec m.Heap m.Block vecPtr oldP 1 1 oldCap [] pa0 sa0 (Nat.max 64 m.reallocStackNeed))
        (by dsimp only [VerifiedLibraries.RustStd.doReserveGrowSpec, asn]; omega)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (cli_do_reserve_grow_atom_ok m vecPtr oldP 1 1 oldCap [] pa0 sa0 hpl hctx hext.runtimeCtx hext.mallocCtx)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hext.runtimeCtx
  have halloc : ∀ pa0 sa0 : Nat,
      AbiCallOk onExit (pl'.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
        (VerifiedLibraries.RustStd.rdlAllocSpec m'.Heap m'.Block pa0 sa0 asn) := fun pa0 sa0 =>
    AbiCallOk.conseq
      (spec := VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa0 sa0 m.mallocStackNeed)
      (by dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, asn]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa0 sa0 hpl.runtime hext.runtimeCtx hext.mallocCtx)
  have hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl'.symAddr "memcpy") ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec dqSrc srcBs) := fun dqSrc srcBs =>
    AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok (pl := pl) dqSrc srcBs hpl.sym_memcpy)
  have herr : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl'.symAddr LibsignalBinary.Proofs.Spqr.Defs.extProstDecodeErrorFromSym) ctx
        (LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec
          m'.Heap m'.Block kindPtr .full kindBytes pa0 sa0 asn) := fun kp kb pa0 sa0 => by
    refine AbiCallOk.conseq
      (spec := LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec
        m.Heap m.Block kp .full kb pa0 sa0 (32 + m.mallocStackNeed))
      (by dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec, asn]; omega)
      (fun _ => Entails.rfl) (fun _ rb' => by
        dsimp only [LibsignalBinary.Proofs.Wire.Prost.prostDecodeErrorFromSpec,
          LibsignalBinary.Proofs.Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec]
        rw [inner0_wire_eq_proto]; exact Entails.rfl)
      (hext.wire.prost_err_from_ok kp .full kb pa0 sa0)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [cliProstBytesMergeSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hbs62, hmax, hpa, hsa⟩ => ?_
  have hspqr := LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge.prost_bytes_merge_of_code
    (pl := pl') m' vtEmpty fnDropEmpty vtEven fnDropEven 48 (48 + m.freeStackNeed) asn
    hdeps (cliWtToSpqr wt) vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs physAvail slotsAvail
    hmax hcode' hven hdec hres_fresh hres_grow hshim halloc hmemcpy herr
  have hstack_le : 224 + max (160 + asn) (max 48 (48 + m.freeStackNeed)) ≤
      224 + cliBytesMergeSubStack m := by
    unfold cliBytesMergeSubStack
    have h64 : 64 ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.le_max_left _ _
    have hm : m.mallocStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hr : m.reallocStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hf : m.freeStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hasn : asn ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      max_le h64 (max_le hm hr)
    omega
  refine Reaches.conseq ?_ ?_ (hspqr rb (224 + cliBytesMergeSubStack m) hsp hstack_le)
  · dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostBytesMergeSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨by rw [cliWtToSpqr_u8]; exact hx0, hx1, hx2, hbs62, hpa, hsa⟩
        Entails.rfl)))
  · intro pc'; dsimp only [LibsignalBinary.Proofs.Spqr.ProtoCodecDefs.prostBytesMergeSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    have hmb := spqr_mergeBytes_eq_cli wt bs
    cases hsp_mb : CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes (cliWtToSpqr wt) bs with
    | ok p =>
      rw [hsp_mb] at hmb; rw [← hmb]
      refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
        pure_sepConj_elim_left fun ⟨hx0', hpa', hsa'⟩ =>
          pure_sepConj_intro_left hx0' (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (m.Heap_mono hpa' hsa'))))
    | error _ =>
      rw [hsp_mb] at hmb; rw [← hmb]
      refine sepExists_elim fun pa' => sepExists_elim fun sa' =>
        pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x0) (m.Heap_mono hpa' hsa')))))

end LibsignalBinary.Proofs.Cli.ParseProstBytes
