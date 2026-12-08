/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges  -- proof-setup: allow-public-import CodecBundle, Bridges, Touched.Native, Touched.MacroWord contracts appear in public certified smoke-test signatures

/-!
# End-to-End Certified Smoke Tests for `CodecSchema` (`CodecSchema/Examples`)

**Not trusted.** Strictly layered above `CodecSchema/{Schema,Leaves,SerSound,Sound,Bridges}` —
zero upward imports of `Templates/*`, `Session/*`, `Form1/*`, or `CompQuerySer`.

Exercises ALL 11 constructors of `WireSchema`/`TagSchema` (`unit`, `bool`, `nat`, `fixed k`,
`bytes b`, `blob b fr`, `prod`, `opt`, `sum`, `list`, `tagged`) and EVERY exported theorem of the
`CodecSchema` engine (including canonical `Touched.Native` / `Touched.MacroWord` bridges,
tight-slope `compileDesPhase_sound_noList`, and `compileSerPhase_sound` for BOTH `s.serStk = 0`
and `s.serStk > 0`) on three realistic multi-constructor wire formats:

1. **`PqRpcQuery`** (mirroring `Native/PqQuerySer.lean`): 5-constructor tagged RPC query combining
   `unit`, `prod`, `opt`, `sum`, `bool`, `nat`, `bytes`, and fixed/sequenced `blob`s with a
   bijective `WireView`, certified end-to-end with `LawfulBitCodec`, canonical
   `Touched.Native.DesFOKNT` (tight slope), `Touched.Native.NSerIT`, `Touched.MacroWord.SerFOKT`,
   `SmallP`, and `QFree`.
2. **`BatchTranscript`** (mirroring `CompQuerySer.lean`): nested `.list` of framed records using
   `.fixed 8`, `.fixed 16`, `.bytes`, `.opt`, `.blob`, `.prod`, and `.list` (requiring a 6-word
   serializer stack `serStk = 6`), certified end-to-end with `subtypeBitCodec` +
   `lawfulBitCodec_subtype`, canonical `Touched.Native.DesFOKNT`, canonical
   `Touched.MacroWord.DesOKT`, stack-buffered `SerFSOKT` (explicit ceiling `H`), phase-level
   `compileSerPhase_sound` at `s.serStk = 6 > 0`, `SmallP`, and `QFree`.
3. **`PhaseEnvelope`**: 3-constructor fixed-cap tagged phase envelope certifying exact static
   bit-length bounds (`[99, 358]` bits), `encode_inj`, tight-slope `compileDesPhase_sound_noList`
   bridged to canonical `Touched.MacroWord.DesOKT`, `compileSerPhase_sound` at `s.serStk = 0`, and
   canonical `Touched.MacroWord.SerOKT` / `SerOKPT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Examples

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram packBits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_uint8
  lawfulBitCodec_list lawfulBitCodec_prod encode_uint8_length)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regLen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rONE rZ rWR rC)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema TagSchema
  WireView compileDesCode compileDesPhaseCode compileSerBlock compileSerPhaseCode)
open Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound (SerFSOKT SerFOKT SerPhaseOKT
  NSerIT)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Sound (DesFOKNT DesOKT CodecBundle)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges (desFOKNT_toTouchedNative
  nserIT_toTouchedNative desOKT_toTouchedMacroWord serFOKT_toTouchedMacroWord
  bundle_desPhase_noList_toTouchedMacroWord bundle_serOKT_toTouchedMacroWord
  bundle_serOKPT_toTouchedMacroWord)

/-! ## §1. Concrete Cryptographic Base Signature & `BaseCodec` -/

/-- Four realistic cryptographic base sorts for wire-protocol smoke tests. -/
inductive DemoBase where
  | bytes
  | key32
  | nonce12
  | keyNonce
  deriving DecidableEq

/-- Concrete signature pairing `DemoBase` with standard Lean wire types. -/
@[expose] def demoSig : Sig where
  Base := DemoBase
  den
    | .bytes => List UInt8
    | .key32 => BitVec 256
    | .nonce12 => BitVec 96
    | .keyNonce => BitVec 256 × BitVec 96
  sz
    | .bytes, xs => xs.length
    | .key32, _ => 1
    | .nonce12, _ => 1
    | .keyNonce, _ => 2

/-- Canonical lawful `BaseCodec` on `demoSig` built from `MainSecurity`'s boundary `BitCodec`s. -/
@[expose] def demoBaseCodec : BaseCodec demoSig where
  enc
    | .bytes, xs => BitCodec.encode (α := List UInt8) xs
    | .key32, k => BitCodec.encode (α := BitVec 256) k
    | .nonce12, n => BitCodec.encode (α := BitVec 96) n
    | .keyNonce, p => BitCodec.encode (α := BitVec 256 × BitVec 96) p
  dec
    | .bytes, bs => BitCodec.decode (α := List UInt8) bs
    | .key32, bs => BitCodec.decode (α := BitVec 256) bs
    | .nonce12, bs => BitCodec.decode (α := BitVec 96) bs
    | .keyNonce, bs => BitCodec.decode (α := BitVec 256 × BitVec 96) bs
  lawful
    | .bytes, xs, rest => lawfulBitCodec_list lawfulBitCodec_uint8 xs rest
    | .key32, k, rest => lawfulBitCodec_bitVec 256 k rest
    | .nonce12, n, rest => lawfulBitCodec_bitVec 96 n rest
    | .keyNonce, p, rest =>
        lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 96) p rest

private theorem encodeList_uint8_eq_encList (xs : List UInt8) :
    BitCodec.encode xs = encList id (xs.map BitCodec.encode) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change true :: (BitCodec.encode x ++ BitCodec.encode tl) =
        true :: (BitCodec.encode x ++ encList id (tl.map BitCodec.encode))
      rw [ih]

theorem demo_bytes_frame_ok (xs : List UInt8) :
    (Frame.listFixed 8).OK (demoBaseCodec.enc .bytes xs) := by
  refine ⟨xs.map BitCodec.encode, ?_, encodeList_uint8_eq_encList xs⟩
  intro c hc
  rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
  exact encode_uint8_length b

private theorem encode_bitVec_length (n : Nat) (v : BitVec n) :
    (BitCodec.encode v).length = n :=
  List.length_ofFn

theorem demo_key32_frame_ok (k : BitVec 256) :
    (Frame.fixed 256).OK (demoBaseCodec.enc .key32 k) :=
  encode_bitVec_length 256 k

theorem demo_nonce12_frame_ok (n : BitVec 96) :
    (Frame.fixed 96).OK (demoBaseCodec.enc .nonce12 n) :=
  encode_bitVec_length 96 n

theorem demo_keyNonce_frame_ok (p : BitVec 256 × BitVec 96) :
    (Frame.seq (.fixed 256) (.fixed 96)).OK (demoBaseCodec.enc .keyNonce p) :=
  ⟨demoBaseCodec.enc .key32 p.1, demoBaseCodec.enc .nonce12 p.2, rfl,
    demo_key32_frame_ok p.1, demo_nonce12_frame_ok p.2⟩

/-- Shorthand base-sort schema constructors pinned to `demoSig`. -/
abbrev demoBytes : WireSchema demoSig (.base DemoBase.bytes) :=
  WireSchema.bytes (S := demoSig) DemoBase.bytes

abbrev demoKey32 : WireSchema demoSig (.base DemoBase.key32) :=
  WireSchema.blob (S := demoSig) DemoBase.key32 (.fixed 256)

abbrev demoNonce12 : WireSchema demoSig (.base DemoBase.nonce12) :=
  WireSchema.blob (S := demoSig) DemoBase.nonce12 (.fixed 96)

abbrev demoKeyNonce : WireSchema demoSig (.base DemoBase.keyNonce) :=
  WireSchema.blob (S := demoSig) DemoBase.keyNonce (.seq (.fixed 256) (.fixed 96))

/-! ## §2. Smoke Test 1: 5-Constructor Tagged `PqRpcQuery` (Mirrors `Native/PqQuerySer.lean`) -/

/-- Five-constructor cryptographic RPC query mirroring PQXDH oracle query families. -/
inductive PqRpcQuery where
  | ping
  | dhPair (pk sk : BitVec 256)
  | aeadSeal (key : BitVec 256) (nonce : BitVec 96) (aad : Option (List UInt8)) (pt : List UInt8)
  | kemDecap (isFinal : Bool) (ctOrIdx : List UInt8 ⊕ Nat)
  | kdfStep (kn : BitVec 256 × BitVec 96)
  deriving DecidableEq

/-- DSL carrier type for `PqRpcQuery`. -/
@[expose] def pqRpcQueryTy : Ty demoSig :=
  .sum .unit
    (.sum (.prod (.base DemoBase.key32) (.base DemoBase.key32))
      (.sum (.prod (.base DemoBase.key32)
              (.prod (.base DemoBase.nonce12)
                (.prod (.opt (.base DemoBase.bytes)) (.base DemoBase.bytes))))
        (.sum (.prod .bool (.sum (.base DemoBase.bytes) .nat))
          (.base DemoBase.keyNonce))))

/-- Declarative 5-branch tagged `WireSchema` exercising `unit`, `bool`, `nat`, `bytes`,
`blob (.fixed _)`, `blob (.seq _ _)`, `prod`, `opt`, `sum`, and `tagged`. -/
@[expose] def pqRpcQuerySchema : WireSchema demoSig pqRpcQueryTy :=
  .tagged
    (.cons .unit
      (.cons (.prod demoKey32 demoKey32)
        (.cons (.prod demoKey32 (.prod demoNonce12 (.prod (.opt demoBytes) demoBytes)))
          (.cons (.prod .bool (.sum demoBytes .nat))
            (.one demoKeyNonce)))))

/-- Bijective `WireView` linking `PqRpcQuery` to `pqRpcQueryTy.denote`. -/
@[expose] def pqRpcQueryView : WireView demoSig PqRpcQuery pqRpcQueryTy where
  toDsl
    | .ping => .inl ()
    | .dhPair pk sk => .inr (.inl (pk, sk))
    | .aeadSeal k n aad pt => .inr (.inr (.inl (k, (n, (aad, pt)))))
    | .kemDecap fin ct => .inr (.inr (.inr (.inl (fin, ct))))
    | .kdfStep kn => .inr (.inr (.inr (.inr kn)))
  ofDsl
    | .inl () => .ping
    | .inr (.inl (pk, sk)) => .dhPair pk sk
    | .inr (.inr (.inl (k, (n, (aad, pt))))) => .aeadSeal k n aad pt
    | .inr (.inr (.inr (.inl (fin, ct)))) => .kemDecap fin ct
    | .inr (.inr (.inr (.inr kn))) => .kdfStep kn
  left_inv
    | .ping => rfl
    | .dhPair _ _ => rfl
    | .aeadSeal _ _ _ _ => rfl
    | .kemDecap _ _ => rfl
    | .kdfStep _ => rfl
  right_inv
    | .inl () => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl (_, (_, (_, _))))) => rfl
    | .inr (.inr (.inr (.inl (_, _)))) => rfl
    | .inr (.inr (.inr (.inr _))) => rfl

theorem pqRpcQuerySchema_valid_all (v : pqRpcQueryTy.denote) :
    pqRpcQuerySchema.Valid demoBaseCodec.enc v := by
  rcases v with ⟨⟩ | ⟨pk, sk⟩ | ⟨k, n, aad, pt⟩ | ⟨fin, ct⟩ | kn
  · trivial
  · exact ⟨demo_key32_frame_ok pk, demo_key32_frame_ok sk⟩
  · refine ⟨demo_key32_frame_ok k, demo_nonce12_frame_ok n, ?_, demo_bytes_frame_ok pt⟩
    cases aad with
    | none => trivial
    | some xs => exact demo_bytes_frame_ok xs
  · cases ct with
    | inl xs => exact ⟨trivial, demo_bytes_frame_ok xs⟩
    | inr m => exact ⟨trivial, trivial⟩
  · exact demo_keyNonce_frame_ok kn

/-- Closed-numeral static metrics of `pqRpcQuerySchema` (verified by `rfl`). -/
theorem pqRpcQuerySchema_metrics :
    pqRpcQuerySchema.wordBits = 5 ∧
    pqRpcQuerySchema.noList = true ∧
    pqRpcQuerySchema.serStk = 0 ∧
    pqRpcQuerySchema.minBits = 2 ∧
    pqRpcQuerySchema.maxFixedBits? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Certified `CodecBundle` for `pqRpcQuerySchema` at any word size `w ≥ 5` (e.g. `w = 64`). -/
theorem pqRpcQueryBundle {w : Nat} (hw : 5 ≤ w) :
    CodecBundle demoBaseCodec w pqRpcQuerySchema :=
  CodecBundle.ofWordBits (by omega) hw

/-- Synthesized `LawfulBitCodec` directly on `PqRpcQuery` via `WireView`. -/
theorem pqRpcQuery_lawfulBitCodec :
    @LawfulBitCodec PqRpcQuery (pqRpcQueryView.toBitCodec demoBaseCodec pqRpcQuerySchema) :=
  (pqRpcQueryBundle (w := 64) (by omega)).view_lawfulBitCodec pqRpcQueryView fun x =>
    pqRpcQuerySchema_valid_all (pqRpcQueryView.toDsl x)

/-- End-to-end tight-slope deserializer Word-RAM certificate for `pqRpcQuerySchema`, outputting
BOTH `CodecSchema.Sound.DesFOKNT` AND canonical `Touched.Native.DesFOKNT`. -/
theorem pqRpcQuery_des_certified {w : Nat} (hw5 : 5 ≤ w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb N : Nat)
    (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → pqRpcQueryTy.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hwN : w ≤ N) (hmax : pqRpcQuerySchema.desMaxK ≤ N) (hoN : o + pqRpcQuerySchema.desCodeLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = pqRpcQuerySchema.encode demoBaseCodec.enc v ∧
      ValFitsW w demoBaseCodec.enc pqRpcQueryTy v)
    (hc : BlockAt p o (compileDesCode w demoBaseCodec.enc (by omega) pqRpcQuerySchema
      (pqRpcQueryBundle hw5).hW inp off dstR o)) :
    QFree (compileDesCode w demoBaseCodec.enc (by omega) pqRpcQuerySchema
      (pqRpcQueryBundle hw5).hW inp off dstR o) ∧
    SmallP N (compileDesCode w demoBaseCodec.enc (by omega) pqRpcQuerySchema
      (pqRpcQueryBundle hw5).hW inp off dstR o) ∧
    DesFOKNT (spec := spec) w M demoBaseCodec.enc p o pqRpcQuerySchema.desCodeLen hb
      inp off inLen dstR Keep pqRpcQueryTy (pqRpcQuerySchema.desSlopeTD w) In ∧
    Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT (spec := spec) w M
      demoBaseCodec.enc p o pqRpcQuerySchema.desCodeLen hb inp off inLen dstR Keep pqRpcQueryTy
      (pqRpcQuerySchema.desSlopeTD w) In := by
  have h := (pqRpcQueryBundle hw5).des_sound_noList (spec := spec) rfl M p o hb N
    inp off inLen dstR Keep In hr hdH hKeep hwN hmax hoN
    (fun bs v hv => let ⟨h1, h2⟩ := hIn bs v hv; ⟨h1, pqRpcQuerySchema_valid_all v, h2⟩) hc
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, desFOKNT_toTouchedNative h.2.2.2.2.1⟩

/-- End-to-end zero-stack serializer Word-RAM certificate for `pqRpcQuerySchema`, outputting
`SmallP`, `QFree`, `SerFOKT`, AND canonical `Touched.MacroWord.SerFOKT`. -/
theorem pqRpcQuery_ser_certified {w : Nat} (hw5 : 5 ≤ w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H N : Nat) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    (hwN : w ≤ N) (hmax : pqRpcQuerySchema.serMaxK ≤ N) (hoN : o + pqRpcQuerySchema.serBlockLen ≤ N)
    (hc : BlockAt p o (compileSerBlock w src lenR pqRpcQuerySchema o)) :
    QFree (compileSerBlock w src lenR pqRpcQuerySchema o) ∧
    SmallP N (compileSerBlock w src lenR pqRpcQuerySchema o) ∧
    SerFOKT (spec := spec) w M demoBaseCodec.enc p o pqRpcQuerySchema.serBlockLen hb
      src regC lenR Keep pqRpcQueryTy
      (fun v => pqRpcQuerySchema.serTD (pqRpcQuerySchema.encode demoBaseCodec.enc v).length)
      (fun n ws v => ws = packBits w (pqRpcQuerySchema.encode demoBaseCodec.enc v) ∧
        n = (pqRpcQuerySchema.encode demoBaseCodec.enc v).length) ∧
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerFOKT (spec := spec) w M
      demoBaseCodec.enc p o pqRpcQuerySchema.serBlockLen hb src regC lenR Keep pqRpcQueryTy
      (fun v => pqRpcQuerySchema.serTD (pqRpcQuerySchema.encode demoBaseCodec.enc v).length)
      (fun n ws v => ws = packBits w (pqRpcQuerySchema.encode demoBaseCodec.enc v) ∧
        n = (pqRpcQuerySchema.encode demoBaseCodec.enc v).length) := by
  have hB := pqRpcQueryBundle hw5
  have h1 := hB.ser_sound (spec := spec) h13 M p o hb H N src hKeep hwN hmax hoN hc
  have h2 := hB.ser_serFOKT (spec := spec) h13 rfl pqRpcQuerySchema_valid_all M p o hb src hKeep hc
  exact ⟨h1.2.1, h1.2.2.1, h2, serFOKT_toTouchedMacroWord h2⟩

/-- Zero-stack `NSerIT` node extracted directly from `pqRpcQueryBundle`. -/
@[expose] def pqRpcQuery_nserIT (w : Nat) (hw5 : 5 ≤ w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    NSerIT w demoBaseCodec.enc lenR pqRpcQueryTy [] :=
  (pqRpcQueryBundle hw5).toNSerIT h13 rfl pqRpcQuerySchema_valid_all []

/-- Canonical `Touched.Native.NSerIT` certificate for `pqRpcQuery_nserIT`. -/
theorem pqRpcQuery_touchedNative_nserIT (w : Nat) (hw5 : 5 ≤ w) (lenR : Fin numRegs)
    (h13 : 13 ≤ lenR.val) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT
      (pqRpcQuery_nserIT w hw5 lenR h13).base :=
  nserIT_toTouchedNative (pqRpcQuery_nserIT w hw5 lenR h13)

/-- Concrete functional round-trip check across all 5 `PqRpcQuery` constructors (kernel-checked). -/
theorem pqRpcQuery_roundtrip_samples :
    let codec := pqRpcQueryView.toBitCodec demoBaseCodec pqRpcQuerySchema
    let s1 := PqRpcQuery.ping
    let s2 := PqRpcQuery.dhPair (BitVec.ofNat 256 7) (BitVec.ofNat 256 13)
    let s3 := PqRpcQuery.aeadSeal (BitVec.ofNat 256 1) (BitVec.ofNat 96 2) (some [1, 2]) [3]
    let s4 := PqRpcQuery.kemDecap true (.inr 42)
    let s5 := PqRpcQuery.kdfStep (BitVec.ofNat 256 5, BitVec.ofNat 96 9)
    codec.decode (codec.encode s1 ++ [true]) = some (s1, [true]) ∧
    codec.decode (codec.encode s2 ++ [false]) = some (s2, [false]) ∧
    codec.decode (codec.encode s3 ++ []) = some (s3, []) ∧
    codec.decode (codec.encode s4 ++ [true, false]) = some (s4, [true, false]) ∧
    codec.decode (codec.encode s5 ++ []) = some (s5, []) :=
  ⟨pqRpcQuery_lawfulBitCodec _ _, pqRpcQuery_lawfulBitCodec _ _, pqRpcQuery_lawfulBitCodec _ _,
    pqRpcQuery_lawfulBitCodec _ _, pqRpcQuery_lawfulBitCodec _ _⟩

/-! ## §3. Smoke Test 2: Nested-List `BatchTranscript` (Mirrors `CompQuerySer.lean`) -/

/-- DSL type for a nested transcript batch:
`List (Nat × List (Nat × Option Bytes × Key32))` where the outer tag is 8-bit fixed and inner
chunk index is 16-bit fixed, exercising nested `.list` (`serStk = 6`) and `.fixed k`. -/
@[expose] def batchTranscriptTy : Ty demoSig :=
  .list (.prod .nat (.list (.prod .nat (.prod (.opt (.base DemoBase.bytes)) (.base DemoBase.key32)))))

/-- Declarative schema with nested `.list` (`serStk = 6`), `.fixed 8`, `.fixed 16`, `.bytes`,
`.opt`, `.blob (.fixed 256)`, and `.prod`. -/
@[expose] def batchTranscriptSchema : WireSchema demoSig batchTranscriptTy :=
  .list (.prod (.fixed 8)
    (.list (.prod (.fixed 16)
      (.prod (.opt demoBytes) demoKey32))))

/-- Decidable validity predicate for `batchTranscriptSchema` (handles `.fixed 8` and `.fixed 16`
range checks while discharging base frames automatically). -/
theorem batchTranscriptSchema_valid_iff
    (v : List (Nat × List (Nat × Option (List UInt8) × BitVec 256))) :
    batchTranscriptSchema.Valid demoBaseCodec.enc v ↔
      ∀ entry ∈ v, entry.1 < 2 ^ 8 ∧ ∀ item ∈ entry.2, item.1 < 2 ^ 16 := by
  constructor
  · intro hv entry hmem
    have ⟨h8, hinner⟩ := hv entry hmem
    exact ⟨h8, fun item hi => (hinner item hi).1⟩
  · intro hv entry hmem
    have ⟨h8, hinner⟩ := hv entry hmem
    refine ⟨h8, fun item hi => ⟨hinner item hi, ?_, demo_key32_frame_ok item.2.2⟩⟩
    cases item.2.1 with
    | none => trivial
    | some xs => exact demo_bytes_frame_ok xs

/-- Boolean checker for `batchTranscriptSchema.Valid`. -/
@[expose] def batchTranscriptCheck
    (v : List (Nat × List (Nat × Option (List UInt8) × BitVec 256))) : Bool :=
  v.all fun entry => decide (entry.1 < 2 ^ 8) && entry.2.all fun item => decide (item.1 < 2 ^ 16)

private theorem batchTranscriptCheck_eq_true
    (v : List (Nat × List (Nat × Option (List UInt8) × BitVec 256))) :
    batchTranscriptCheck v = true ↔ batchTranscriptSchema.Valid demoBaseCodec.enc v := by
  rw [batchTranscriptSchema_valid_iff]
  simp [batchTranscriptCheck, List.all_eq_true]

/-- Decidable instance for `batchTranscriptSchema.Valid`, enabling `subtypeBitCodec`. -/
def batchTranscriptSchema_decValid (v : batchTranscriptTy.denote) :
    Decidable (batchTranscriptSchema.Valid demoBaseCodec.enc v) :=
  decidable_of_iff (batchTranscriptCheck v = true) (batchTranscriptCheck_eq_true v)

/-- Closed-numeral static metrics of `batchTranscriptSchema` (nested `.list` requires `serStk = 6`
and `wordBits = 16`). -/
theorem batchTranscriptSchema_metrics :
    batchTranscriptSchema.wordBits = 16 ∧
    batchTranscriptSchema.noList = false ∧
    batchTranscriptSchema.serStk = 6 ∧
    batchTranscriptSchema.minBits = 1 ∧
    batchTranscriptSchema.maxFixedBits? = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Certified `CodecBundle` for `batchTranscriptSchema` at any word size `w ≥ 16`. -/
theorem batchTranscriptBundle {w : Nat} (hw : 16 ≤ w) :
    CodecBundle demoBaseCodec w batchTranscriptSchema :=
  CodecBundle.ofWordBits (by omega) hw

/-- Unconditional `LawfulBitCodec` on the bounded subtype `{v // batchTranscriptSchema.Valid ... v}`. -/
theorem batchTranscript_lawfulBitCodec_subtype :
    @LawfulBitCodec {v : batchTranscriptTy.denote //
        batchTranscriptSchema.Valid demoBaseCodec.enc v}
      (batchTranscriptSchema.subtypeBitCodec demoBaseCodec batchTranscriptSchema_decValid) :=
  batchTranscriptSchema.lawfulBitCodec_subtype demoBaseCodec batchTranscriptSchema_decValid

/-- End-to-end Word-RAM deserializer (canonical `Touched.Native.DesFOKNT` +
`Touched.MacroWord.DesOKT`), stack-buffered serializer (`SerFSOKT` with explicit heap ceiling `H`
and `serStk = 6`), AND phase-level stack-buffered serializer (`SerPhaseOKT` via
`compileSerPhase_sound` at `s.serStk = 6 > 0`) for nested-list `batchTranscriptSchema`. -/
theorem batchTranscript_full_certified {w : Nat} (hw16 : 16 ≤ w) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs)
    (oD oP oS oSP extra hb H Hmax T tS N : Nat) (inp off inLen dstR src : Fin numRegs)
    (KeepD KeepS : Fin numRegs → Prop)
    (In : List Bool → batchTranscriptTy.denote → Prop)
    (Pser : batchTranscriptTy.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeepD : ∀ i, KeepD i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hKeepS : ∀ i, KeepS i → SerKeepN lenR i)
    (hwN : w ≤ N) (hoff : extra + 6 ≤ N)
    (hmaxD : batchTranscriptSchema.desMaxK ≤ N) (hmaxS : batchTranscriptSchema.serMaxK ≤ N)
    (hoD : oD + batchTranscriptSchema.desCodeLen ≤ N)
    (hoP : oP + batchTranscriptSchema.desPhaseLen ≤ N)
    (hoS : oS + batchTranscriptSchema.serBlockLen ≤ N)
    (hoSP : oSP + batchTranscriptSchema.serPhaseLen ≤ N)
    (hIn : ∀ bs v, In bs v → bs = batchTranscriptSchema.encode demoBaseCodec.enc v ∧
      batchTranscriptSchema.Valid demoBaseCodec.enc v ∧
      ValFitsW w demoBaseCodec.enc batchTranscriptTy v ∧
      batchTranscriptSchema.desTD w bs.length ≤ T)
    (hPser : ∀ v, Pser v → batchTranscriptSchema.Valid demoBaseCodec.enc v ∧
      extra + 6 + batchTranscriptSchema.serTD
        (batchTranscriptSchema.encode demoBaseCodec.enc v).length ≤ tS)
    (hcD : BlockAt p oD (compileDesCode w demoBaseCodec.enc (by omega) batchTranscriptSchema
      (batchTranscriptBundle hw16).hW inp off dstR oD))
    (hcP : BlockAt p oP (compileDesPhaseCode w demoBaseCodec.enc (by omega) batchTranscriptSchema
      (batchTranscriptBundle hw16).hW oP))
    (hcS : BlockAt p oS (compileSerBlock w src lenR batchTranscriptSchema oS))
    (hcSP : BlockAt p oSP (compileSerPhaseCode w batchTranscriptSchema extra oSP)) :
    Computational.Proofs.WordRAM.Compile.Touched.Native.DesFOKNT (spec := spec) w M
      demoBaseCodec.enc p oD batchTranscriptSchema.desCodeLen hb inp off inLen dstR KeepD
      batchTranscriptTy (batchTranscriptSchema.desTD w) In ∧
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT (spec := spec) w M
      demoBaseCodec.enc p oP batchTranscriptSchema.desPhaseLen hb (4 + T) batchTranscriptTy In ∧
    SerFSOKT (spec := spec) w M demoBaseCodec.enc p oS batchTranscriptSchema.serBlockLen 6 hb H
      src regC lenR KeepS batchTranscriptTy
      (batchTranscriptSchema.Valid demoBaseCodec.enc)
      (fun v => batchTranscriptSchema.serTD (batchTranscriptSchema.encode demoBaseCodec.enc v).length)
      (fun n ws v => ws = packBits w (batchTranscriptSchema.encode demoBaseCodec.enc v) ∧
        n = (batchTranscriptSchema.encode demoBaseCodec.enc v).length) ∧
    SerPhaseOKT (spec := spec) w M demoBaseCodec.enc p oSP batchTranscriptSchema.serPhaseLen
      extra hb Hmax tS batchTranscriptTy Pser
      (fun bs v => bs = batchTranscriptSchema.encode demoBaseCodec.enc v) ∧
    QFree (compileSerPhaseCode w batchTranscriptSchema extra oSP) ∧
    SmallP N (compileSerPhaseCode w batchTranscriptSchema extra oSP) := by
  have hB := batchTranscriptBundle hw16
  have hD := hB.des_sound (spec := spec) M p oD hb N inp off inLen dstR KeepD In
    hr hdH hKeepD hwN hmaxD hoD
    (fun bs v hv => let ⟨h1, h2, h3, _⟩ := hIn bs v hv; ⟨h1, h2, h3⟩) hcD
  have hP := hB.desPhase_sound (spec := spec) M p oP hb T N In hwN hmaxD hoP hIn hcP
  have hS := hB.ser_sound (spec := spec) h13 M p oS hb H N src hKeepS hwN hmaxS hoS hcS
  have hSP := hB.serPhase_sound (spec := spec) M p oSP extra hb Hmax tS N Pser
    (fun v hv => (hPser v hv).1) (fun v hv => (hPser v hv).2) hwN hoff hmaxS hoSP hcSP
  exact ⟨desFOKNT_toTouchedNative hD.2.2.2.2.1, desOKT_toTouchedMacroWord hP.2.2.2.1,
    hS.2.2.2.2.1, hSP.2.2.2.1, hSP.2.1, hSP.2.2.1⟩

/-! ## §4. Smoke Test 3: Fixed-Cap 3-Constructor `PhaseEnvelope` (Exact Bit-Length Bounds) -/

/-- DSL type for a fixed-cap 3-constructor protocol phase envelope (handshake init / ack / key). -/
@[expose] def phaseEnvelopeTy : Ty demoSig :=
  .sum (.prod .bool (.base DemoBase.nonce12))
    (.sum (.prod (.base DemoBase.key32) (.opt (.base DemoBase.nonce12)))
      (.base DemoBase.keyNonce))

/-- Fixed-cap tagged schema with statically computable bit-length upper bound `maxFixedBits?`. -/
@[expose] def phaseEnvelopeSchema : WireSchema demoSig phaseEnvelopeTy :=
  .tagged
    (.cons (.prod .bool demoNonce12)
      (.cons (.prod demoKey32 (.opt demoNonce12))
        (.one demoKeyNonce)))

theorem phaseEnvelopeSchema_valid_all (v : phaseEnvelopeTy.denote) :
    phaseEnvelopeSchema.Valid demoBaseCodec.enc v := by
  rcases v with ⟨_, n⟩ | ⟨k, on⟩ | kn
  · exact ⟨trivial, demo_nonce12_frame_ok n⟩
  · refine ⟨demo_key32_frame_ok k, ?_⟩
    cases on with
    | none => trivial
    | some n => exact demo_nonce12_frame_ok n
  · exact demo_keyNonce_frame_ok kn

private theorem phaseEnvelopeSchema_maxFixed :
    phaseEnvelopeSchema.maxFixedBits? = some 358 := by
  have h0 : (BitCodec.encode (0 : Nat)).length = 2 := by
    simp [BitCodec.encode, MainSecurity.natToBits]
  have h1 : (BitCodec.encode (1 : Nat)).length = 4 := by
    simp [BitCodec.encode, MainSecurity.natToBits]
  have h2 : (BitCodec.encode (2 : Nat)).length = 6 := by
    simp [BitCodec.encode, MainSecurity.natToBits]
  simp [phaseEnvelopeSchema, demoKey32, demoNonce12, demoKeyNonce,
    WireSchema.maxFixedBits?, TagSchema.maxFixedBits?,
    Computational.Proofs.WordRAM.Compile.CodecSchema.Schema.frameFixedBits?, h0, h1, h2]

/-- Exact closed-numeral bit-length bounds: every `PhaseEnvelope` encodes into `[99, 358]` bits! -/
theorem phaseEnvelopeSchema_metrics :
    phaseEnvelopeSchema.wordBits = 3 ∧
    phaseEnvelopeSchema.noList = true ∧
    phaseEnvelopeSchema.serStk = 0 ∧
    phaseEnvelopeSchema.minBits = 99 ∧
    phaseEnvelopeSchema.maxFixedBits? = some 358 :=
  ⟨rfl, rfl, rfl, rfl, phaseEnvelopeSchema_maxFixed⟩

/-- Every `PhaseEnvelope` encoding has bit length strictly within `[99, 358]`, is injective,
and satisfies unconditional `LawfulBitCodec`! -/
theorem phaseEnvelope_bit_bounds_and_codec :
    (∀ v : phaseEnvelopeTy.denote,
      99 ≤ (phaseEnvelopeSchema.encode demoBaseCodec.enc v).length ∧
      (phaseEnvelopeSchema.encode demoBaseCodec.enc v).length ≤ 358) ∧
    (∀ v₁ v₂ : phaseEnvelopeTy.denote,
      phaseEnvelopeSchema.encode demoBaseCodec.enc v₁ =
        phaseEnvelopeSchema.encode demoBaseCodec.enc v₂ → v₁ = v₂) ∧
    @LawfulBitCodec phaseEnvelopeTy.denote (phaseEnvelopeSchema.toBitCodec demoBaseCodec) := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun v₁ v₂ heq => ?_, ?_⟩
  · exact phaseEnvelopeSchema.minBits_le_encode demoBaseCodec.enc v
      (phaseEnvelopeSchema_valid_all v)
  · exact phaseEnvelopeSchema.encode_length_le_of_maxFixed demoBaseCodec.enc v 358
      (phaseEnvelopeSchema_valid_all v) phaseEnvelopeSchema_maxFixed
  · exact phaseEnvelopeSchema.encode_inj demoBaseCodec
      (phaseEnvelopeSchema_valid_all v₁) (phaseEnvelopeSchema_valid_all v₂) heq
  · exact (CodecBundle.ofWordBits (bc := demoBaseCodec) (w := 64) (s := phaseEnvelopeSchema)
      (by omega) (by decide)).lawfulBitCodec phaseEnvelopeSchema_valid_all

/-- Uniform tight-slope phase-wrapper deserializer (`compileDesPhase_sound_noList` bridged to
canonical `Touched.MacroWord.DesOKT` with tight `desSlopeTD w 358`), zero-stack phase serializer
(`compileSerPhase_sound` at `s.serStk = 0`), AND canonical `Touched.MacroWord.SerOKT` / `SerOKPT`
certificate for `phaseEnvelopeSchema`! -/
theorem phaseEnvelope_phase_certified {w : Nat} (hw3 : 3 ≤ w)
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (oP oS oSP hb Hmax N : Nat)
    (hwN : w ≤ N)
    (hmaxD : phaseEnvelopeSchema.desMaxK ≤ N) (hmaxS : phaseEnvelopeSchema.serMaxK ≤ N)
    (hoP : oP + phaseEnvelopeSchema.desPhaseLen ≤ N)
    (hoSP : oSP + phaseEnvelopeSchema.serPhaseLen ≤ N)
    (hcP : BlockAt p oP (compileDesPhaseCode w demoBaseCodec.enc (by omega) phaseEnvelopeSchema
      (CodecBundle.ofWordBits (bc := demoBaseCodec) (w := w) (s := phaseEnvelopeSchema)
        (by omega) hw3).hW oP))
    (hcS : BlockAt p oS (compileSerBlock w regX regLen phaseEnvelopeSchema oS))
    (hcSP : BlockAt p oSP (compileSerPhaseCode w phaseEnvelopeSchema 0 oSP)) :
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.DesOKT (spec := spec) w M
      demoBaseCodec.enc p oP phaseEnvelopeSchema.desPhaseLen hb
      (4 + phaseEnvelopeSchema.desSlopeTD w 358) phaseEnvelopeTy
      (fun bs v => bs = phaseEnvelopeSchema.encode demoBaseCodec.enc v ∧
        ValFitsW w demoBaseCodec.enc phaseEnvelopeTy v) ∧
    SerPhaseOKT (spec := spec) w M demoBaseCodec.enc p oSP phaseEnvelopeSchema.serPhaseLen 0
      hb Hmax (phaseEnvelopeSchema.serTD 358) phaseEnvelopeTy (fun _ => True)
      (fun bs v => bs = phaseEnvelopeSchema.encode demoBaseCodec.enc v) ∧
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKT (spec := spec) w M
      demoBaseCodec.enc p oS phaseEnvelopeSchema.serBlockLen hb Hmax
      (2 * phaseEnvelopeSchema.serTD 358) phaseEnvelopeTy
      (fun bs v => ∃ k, k < w ∧ bs = phaseEnvelopeSchema.encode demoBaseCodec.enc v ++
        List.replicate k false ∧
        phaseEnvelopeSchema.decode demoBaseCodec.dec bs = some (v, List.replicate k false)) ∧
    Computational.Proofs.WordRAM.Compile.Touched.MacroWord.SerOKPT (spec := spec) w M
      demoBaseCodec.enc p oS phaseEnvelopeSchema.serBlockLen hb Hmax
      (2 * phaseEnvelopeSchema.serTD 358) phaseEnvelopeTy (fun _ => True)
      (fun bs v => ∃ k, k < w ∧ bs = phaseEnvelopeSchema.encode demoBaseCodec.enc v ++
        List.replicate k false ∧
        phaseEnvelopeSchema.decode demoBaseCodec.dec bs = some (v, List.replicate k false)) ∧
    QFree (compileSerPhaseCode w phaseEnvelopeSchema 0 oSP) ∧
    SmallP N (compileSerPhaseCode w phaseEnvelopeSchema 0 oSP) := by
  have hB : CodecBundle demoBaseCodec w phaseEnvelopeSchema :=
    CodecBundle.ofWordBits (by omega) hw3
  have hSlopeMono : Monotone (phaseEnvelopeSchema.desSlopeTD w) :=
    phaseEnvelopeSchema.desSlopeTD_mono w
  have hSerMono : Monotone phaseEnvelopeSchema.serTD := phaseEnvelopeSchema.serTD_mono
  have hP := bundle_desPhase_noList_toTouchedMacroWord (spec := spec) hB rfl M p oP hb
    (phaseEnvelopeSchema.desSlopeTD w 358) N
    (fun bs v => bs = phaseEnvelopeSchema.encode demoBaseCodec.enc v ∧
      ValFitsW w demoBaseCodec.enc phaseEnvelopeTy v)
    hwN hmaxD hoP
    (fun bs v ⟨hbs, hfit⟩ => ⟨hbs, phaseEnvelopeSchema_valid_all v, hfit, by
      rw [hbs]
      exact hSlopeMono (phaseEnvelope_bit_bounds_and_codec.1 v).2⟩) hcP
  have hSP := hB.serPhase_sound (spec := spec) M p oSP 0 hb Hmax (phaseEnvelopeSchema.serTD 358) N
    (fun _ => True) (fun v _ => phaseEnvelopeSchema_valid_all v)
    (fun v _ => by
      change 0 + 0 + _ ≤ _
      have := hSerMono (phaseEnvelope_bit_bounds_and_codec.1 v).2
      omega)
    hwN (by change 0 + 0 ≤ N; omega) hmaxS hoSP hcSP
  have hOKT := bundle_serOKT_toTouchedMacroWord (spec := spec) hB rfl phaseEnvelopeSchema_valid_all
    M p oS hb Hmax (2 * phaseEnvelopeSchema.serTD 358)
    (fun v => by have := hSerMono (phaseEnvelope_bit_bounds_and_codec.1 v).2; omega) hcS
  have hOKPT := bundle_serOKPT_toTouchedMacroWord (spec := spec) hB rfl
    phaseEnvelopeSchema_valid_all M p oS hb Hmax (2 * phaseEnvelopeSchema.serTD 358) (fun _ => True)
    (fun v => by have := hSerMono (phaseEnvelope_bit_bounds_and_codec.1 v).2; omega) hcS
  exact ⟨hP, hSP.2.2.2.1, hOKT, hOKPT, hSP.2.1, hSP.2.2.1⟩

end Computational.Proofs.WordRAM.Compile.CodecSchema.Examples
