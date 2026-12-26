/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Go 1.28 `gopclntab` & Stack-Map Metadata Decoders (`ProofLib.Arm64.Go.Pcln`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - Go 1.28 (`linux/arm64`, `magic = 0xfffffff1`) `internal/abi` metadata constants.
  - Shared metadata schema: `PcRange`, `StackMap`, `StackObjectRecord`, `DecodedGoFuncMeta`, and
    `RawGoFuncBytes`.
  - Kernel-reducible, fail-closed binary decoders matching `runtime/symtab.go` and
    `runtime/stack.go`: `decodePctab`, `decodeStackMap`, `decodeStackObjects`, and
    `checkPclnBytes`.
  - PC-range lookup helpers (`lookupPcRange`, `lookupPcValWithStart`, `lookupPcVal`,
    `lookupPcDataWithStart`) and bitmap accessors (`StackMap.getBit`, `StackObjectRecord.getBit`).
  - Soundness theorems: `checkPclnBytes_sound`, `lookupPcRange_spec`, `lookupPcValWithStart_spec`,
    `lookupPcVal_spec`, `lookupPcDataWithStart_spec`, `decodeStackMap_wf`, and
    `decodeStackObjects_wf`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Go

public section

/-! ## Go 1.28 `internal/abi` and ARM64 Frame Constants -/

/-- `abi.Go120PCLnTabMagic` / `abi.CurrentPCLnTabMagic` (Go 1.20–1.28). -/
@[expose] def go120PclnTabMagic : Nat := 0xfffffff1

/-- AArch64 instruction quantum in bytes (`sys.PCQuantum`). -/
@[expose] def pcQuantum : Nat := 4

/-- AArch64 pointer width in bytes (`goarch.PtrSize`). -/
@[expose] def ptrSize : Nat := 8

/-- Minimum line-code quantum in `pcHeader` for AArch64. -/
@[expose] def minLC : Nat := 4

/-- AArch64 stack alignment in bytes (`sys.StackAlign`). -/
@[expose] def stackAlign : Nat := 16

/-- AArch64 minimum frame size (`sys.MinFrameSize`, saved LR slot). -/
@[expose] def minFrameSize : Nat := 8

/-- `abi.ArgsSizeUnknown` sentinel (`-0x80000000`). -/
@[expose] def argsSizeUnknown : Int := -0x80000000

/-- `abi.PCDATA_UnsafePoint`. -/
@[expose] def pcdataUnsafePoint : Nat := 0
/-- `abi.PCDATA_StackMapIndex`. -/
@[expose] def pcdataStackMapIndex : Nat := 1
/-- `abi.PCDATA_InlTreeIndex`. -/
@[expose] def pcdataInlTreeIndex : Nat := 2
/-- `abi.PCDATA_ArgLiveIndex`. -/
@[expose] def pcdataArgLiveIndex : Nat := 3
/-- `abi.PCDATA_PanicBounds`. -/
@[expose] def pcdataPanicBounds : Nat := 4

/-- `abi.FUNCDATA_ArgsPointerMaps`. -/
@[expose] def funcdataArgsPointerMaps : Nat := 0
/-- `abi.FUNCDATA_LocalsPointerMaps`. -/
@[expose] def funcdataLocalsPointerMaps : Nat := 1
/-- `abi.FUNCDATA_StackObjects`. -/
@[expose] def funcdataStackObjects : Nat := 2

/-- `abi.UnsafePointSafe`. -/
@[expose] def unsafePointSafe : Int := -1
/-- `abi.UnsafePointUnsafe`. -/
@[expose] def unsafePointUnsafe : Int := -2
/-- `abi.UnsafePointRestart1`. -/
@[expose] def unsafePointRestart1 : Int := -3
/-- `abi.UnsafePointRestart2`. -/
@[expose] def unsafePointRestart2 : Int := -4
/-- `abi.UnsafePointRestartAtEntry`. -/
@[expose] def unsafePointRestartAtEntry : Int := -5

/-- `abi.FuncFlagTopFrame`. -/
@[expose] def funcFlagTopFrame : Nat := 1
/-- `abi.FuncFlagSPWrite`. -/
@[expose] def funcFlagSPWrite : Nat := 2
/-- `abi.FuncFlagAsm`. -/
@[expose] def funcFlagAsm : Nat := 4

/-- Maximum `pc - startpc` distance accepted by `runtime.isAsyncSafePoint` for restartable
    sequences (`UnsafePointRestart1` / `UnsafePointRestart2`). -/
@[expose] def maxRestartDelta : Nat := 20

/-! ## Shared Metadata Schema -/

/-- Half-open PC-offset range `[startOff, endOff)` (relative to function entry) mapped to `val`. -/
structure PcRange where
  startOff : Nat
  endOff   : Nat
  val      : Int
  deriving Repr

/-- Decoded `runtime.stackmap`: `n` bitmaps of `nbit` bits each, packed row-major on byte
    boundaries. -/
structure StackMap where
  n        : Nat
  nbit     : Nat
  bytedata : List UInt8
  deriving Repr

/-- Decoded `runtime.stackObjectRecord` paired with its `gcdata` pointer-bitmask slice from
    `moduledata.rodata + gcdataOff`. Negative `off` is relative to `varp`; non-negative `off` is
    relative to `argp`. -/
structure StackObjectRecord where
  off       : Int
  size      : Nat
  ptrBytes  : Nat
  gcdataOff : Nat
  gcbits    : List UInt8
  deriving Repr

/-- Decoded per-function `gopclntab` and `FUNCDATA` metadata for a single Go function. -/
structure DecodedGoFuncMeta where
  name         : String
  entryAddr    : Nat
  endAddr      : Nat
  argsSize     : Int
  deferReturn  : Nat
  funcId       : Nat
  flags        : Nat
  pcsp         : List PcRange
  unsafePoint  : List PcRange
  stackMapIdx  : List PcRange
  argsMap      : Option StackMap
  localsMap    : Option StackMap
  stackObjects : List StackObjectRecord
  deriving Repr

/-- Raw ELF byte slices backing a `DecodedGoFuncMeta`. An empty `pc*Bytes` list represents an
    absent table (`off == 0` in `_func`). -/
structure RawGoFuncBytes where
  pcspBytes         : List UInt8
  unsafePointBytes  : List UInt8
  stackMapIdxBytes  : List UInt8
  argsMapBytes      : Option (List UInt8)
  localsMapBytes    : Option (List UInt8)
  stackObjectsBytes : Option (List UInt8)
  stkObjGcbits      : List (List UInt8)
  deriving Repr

@[expose] section
deriving instance DecidableEq, BEq for
  PcRange, StackMap, StackObjectRecord, DecodedGoFuncMeta, RawGoFuncBytes
end

/-! ## Bitmap Accessors & Well-Formedness -/

/-- Test bit `bitIdx` in a little-endian packed byte slice. -/
@[expose] def getByteBit (bs : List UInt8) (bitIdx : Nat) : Bool :=
  (bs[bitIdx / 8]?).elim false (fun b => ((b.toNat >>> (bitIdx % 8)) &&& 1) == 1)

/-- Number of bytes per row in a `StackMap` (`(nbit + 7) / 8`). -/
@[expose] def StackMap.rowBytes (m : StackMap) : Nat :=
  (m.nbit + 7) / 8

/-- True when `m.bytedata` has the exact packed length `m.n * m.rowBytes`. -/
@[expose] def StackMap.wf (m : StackMap) : Bool :=
  Nat.beq m.bytedata.length (m.n * m.rowBytes)

/-- Read bit `bit` of bitmap row `row` in `m` (`false` when out of bounds). -/
@[expose] def StackMap.getBit (m : StackMap) (row bit : Nat) : Bool :=
  Nat.blt row m.n && Nat.blt bit m.nbit &&
    getByteBit m.bytedata (row * m.rowBytes * 8 + bit)

/-- Number of pointer-sized words covered by `r.ptrBytes`. -/
@[expose] def StackObjectRecord.ptrWords (r : StackObjectRecord) : Nat :=
  r.ptrBytes / ptrSize

/-- Expected byte length of `r.gcbits` (`((ptrBytes / 8) + 7) / 8`). -/
@[expose] def StackObjectRecord.gcbitsLen (r : StackObjectRecord) : Nat :=
  (r.ptrWords + 7) / 8

/-- True when `r` has consistent `ptrBytes` and exact `gcbits` slice length. -/
@[expose] def StackObjectRecord.wf (r : StackObjectRecord) : Bool :=
  Nat.ble r.ptrBytes r.size && Nat.beq (r.ptrBytes % ptrSize) 0 &&
    Nat.beq r.gcbits.length r.gcbitsLen

/-- Read pointer-bit `wordIdx` of `r.gcbits` (`false` when out of bounds). -/
@[expose] def StackObjectRecord.getBit (r : StackObjectRecord) (wordIdx : Nat) : Bool :=
  Nat.blt wordIdx r.ptrWords && getByteBit r.gcbits wordIdx

/-! ## Kernel-Friendly Structural Equality Helpers -/

/-- Byte-list equality via `Nat.beq` for fast kernel reduction across module boundaries. -/
@[expose] def beqBytes : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.toNat b.toNat && beqBytes as bs
  | _, _ => false

/-- Kernel-exposed equality on `PcRange`. -/
@[expose] def PcRange.beq (a b : PcRange) : Bool :=
  Nat.beq a.startOff b.startOff && Nat.beq a.endOff b.endOff && decide (a.val = b.val)

/-- Kernel-exposed equality on `List PcRange`. -/
@[expose] def beqPcRanges : List PcRange → List PcRange → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && beqPcRanges as bs
  | _, _ => false

/-- Kernel-exposed equality on `StackMap`. -/
@[expose] def StackMap.beq (a b : StackMap) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.nbit b.nbit && beqBytes a.bytedata b.bytedata

/-- Kernel-exposed equality on `Option StackMap`. -/
@[expose] def beqOptStackMap : Option StackMap → Option StackMap → Bool
  | none, none => true
  | some a, some b => a.beq b
  | _, _ => false

/-- Kernel-exposed equality on `StackObjectRecord`. -/
@[expose] def StackObjectRecord.beq (a b : StackObjectRecord) : Bool :=
  decide (a.off = b.off) && Nat.beq a.size b.size && Nat.beq a.ptrBytes b.ptrBytes &&
    Nat.beq a.gcdataOff b.gcdataOff && beqBytes a.gcbits b.gcbits

/-- Kernel-exposed equality on `List StackObjectRecord`. -/
@[expose] def beqStackObjects : List StackObjectRecord → List StackObjectRecord → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && beqStackObjects as bs
  | _, _ => false

/-! ## Little-Endian & Varint Decoders -/

/-- Interpret an unsigned 32-bit `Nat` (`< 2^32`) as a signed two's-complement `Int`. -/
@[expose] def u32ToI32 (u : Nat) : Int :=
  if Nat.blt u 0x80000000 then (u : Int) else (u : Int) - 0x100000000

/-- Wrap an `Int` modulo `2^32` into signed `int32` range `[-2^31, 2^31)`. -/
@[expose] def wrapI32 (v : Int) : Int :=
  let m := v % 0x100000000
  if decide (m < 0x80000000) then m else m - 0x100000000

/-- Decode a little-endian `uint32` prefix. -/
@[expose] def readU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24), rest)
  | _ => none

/-- Decode a little-endian `int32` prefix. -/
@[expose] def readI32LE (bs : List UInt8) : Option (Int × List UInt8) :=
  (readU32LE bs).map (fun p => (u32ToI32 p.1, p.2))

/-- Decode a little-endian `uint64` prefix. -/
@[expose] def readU64LE (bs : List UInt8) : Option (Nat × List UInt8) :=
  (readU32LE bs).bind (fun p0 =>
    (readU32LE p0.2).map (fun p1 => (p0.1 + (p1.1 <<< 32), p1.2)))

/-- Read a Go `runtime.readvarint` unsigned 32-bit LEB128 varint (with `shift & 31`). -/
@[expose] def readVarintAux : List UInt8 → Nat → Nat → Option (Nat × List UInt8)
  | [], _, _ => none
  | b :: rest, acc, shift =>
    let bv := b.toNat
    let acc' := (acc ||| ((bv &&& 0x7f) <<< (shift &&& 31))) % 0x100000000
    if Nat.blt bv 0x80 then some (acc', rest)
    else readVarintAux rest acc' (shift + 7)

/-- Read a single Go `pctab` varint from `bs`. -/
@[expose] def readVarint (bs : List UInt8) : Option (Nat × List UInt8) :=
  readVarintAux bs 0 0

/-- Zig-zag decode matching `int32(-(uv & 1) ^ (uv >> 1))` for `uv < 2^32`. -/
@[expose] def zigzagDecode (uv : Nat) : Int :=
  if Nat.beq (uv % 2) 0 then ((uv / 2 : Nat) : Int)
  else -(((uv / 2 : Nat) : Int) + 1)

/-- Fuel-bounded `runtime.step` loop decoding a Go `pctab` byte stream into `PcRange`s.
    Matches Go's `runtime/symtab.go` (`step`), which tests `p[0] == 0 && !first` on the raw
    leading byte before invoking `readvarint` (so a non-canonical `0x80 0x00` is a delta-0 entry,
    not a terminator). -/
@[expose] def decodePctabAux :
    Nat → List UInt8 → Nat → Int → Bool → List PcRange → Option (List PcRange)
  | 0, _, _, _, _, _ => none
  | _ + 1, [], _, _, _, _ => none
  | fuel + 1, b :: rest, pc, val, first, acc =>
    if !first && Nat.beq b.toNat 0 then
      some acc.reverse
    else
      (readVarint (b :: rest)).bind (fun uv =>
        (readVarint uv.2).bind (fun pd =>
          let val' := wrapI32 (val + zigzagDecode uv.1)
          let pc' := pc + ((pd.1 * pcQuantum) % 0x100000000)
          let r : PcRange := { startOff := pc, endOff := pc', val := val' }
          decodePctabAux fuel pd.2 pc' val' false (r :: acc)))

/-- Decode a Go `pctab` byte stream (`[]` denotes an absent table, `off == 0`). -/
@[expose] def decodePctab : List UInt8 → Option (List PcRange)
  | [] => some []
  | b :: rest => decodePctabAux (rest.length + 2) (b :: rest) 0 (-1) true []

/-- Decode a `runtime.stackmap` from its exact raw byte slice (`8 + n * rowBytes` bytes). -/
@[expose] def decodeStackMap (bs : List UInt8) : Option StackMap :=
  (readI32LE bs).bind (fun pn =>
    (readI32LE pn.2).bind (fun pnb =>
      if decide (0 ≤ pn.1) && decide (0 ≤ pnb.1) then
        let n := pn.1.toNat
        let nbit := pnb.1.toNat
        let rb := (nbit + 7) / 8
        if Nat.beq pnb.2.length (n * rb) then
          some { n := n, nbit := nbit, bytedata := pnb.2 }
        else none
      else none))

/-- Decode `count` consecutive 16-byte `runtime.stackObjectRecord` entries paired with `gcbits`. -/
@[expose] def decodeStackObjectsAux :
    Nat → List UInt8 → List (List UInt8) → List StackObjectRecord →
      Option (List StackObjectRecord)
  | 0, [], [], acc => some acc.reverse
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | k + 1, bs, gcb :: gcbs, acc =>
    (readI32LE bs).bind (fun pOff =>
      (readI32LE pOff.2).bind (fun pSz =>
        (readI32LE pSz.2).bind (fun pPb =>
          (readU32LE pPb.2).bind (fun pGc =>
            if decide (0 ≤ pSz.1) && decide (0 ≤ pPb.1) then
              let rec_ : StackObjectRecord :=
                { off := pOff.1, size := pSz.1.toNat, ptrBytes := pPb.1.toNat,
                  gcdataOff := pGc.1, gcbits := gcb }
              if rec_.wf then decodeStackObjectsAux k pGc.2 gcbs (rec_ :: acc)
              else none
            else none))))

/-- Decode a `FUNCDATA_StackObjects` slice (`u64` count followed by `count` 16-byte records)
    together with the per-record `gcbits` slices read from `moduledata.rodata`. -/
@[expose] def decodeStackObjects (bs : List UInt8) (gcbitsList : List (List UInt8)) :
    Option (List StackObjectRecord) :=
  (readU64LE bs).bind (fun pc =>
    if Nat.beq pc.2.length (pc.1 * 16) && Nat.beq gcbitsList.length pc.1 then
      decodeStackObjectsAux pc.1 pc.2 gcbitsList []
    else none)

/-- Decode an optional `StackMap` byte slice. -/
@[expose] def decodeOptStackMap : Option (List UInt8) → Option (Option StackMap)
  | none => some none
  | some bs => (decodeStackMap bs).map some

/-- Decode an optional `FUNCDATA_StackObjects` byte slice and its `gcbits` slices. -/
@[expose] def decodeOptStackObjects :
    Option (List UInt8) → List (List UInt8) → Option (List StackObjectRecord)
  | none, [] => some []
  | none, _ :: _ => none
  | some bs, gcbs => decodeStackObjects bs gcbs

/-- Check that `raw` decodes cleanly to the exact tables stored in `m`. -/
@[expose] def checkPclnBytes (raw : RawGoFuncBytes) (m : DecodedGoFuncMeta) : Bool :=
  (decodePctab raw.pcspBytes).elim false (beqPcRanges · m.pcsp) &&
  (decodePctab raw.unsafePointBytes).elim false (beqPcRanges · m.unsafePoint) &&
  (decodePctab raw.stackMapIdxBytes).elim false (beqPcRanges · m.stackMapIdx) &&
  (decodeOptStackMap raw.argsMapBytes).elim false (beqOptStackMap · m.argsMap) &&
  (decodeOptStackMap raw.localsMapBytes).elim false (beqOptStackMap · m.localsMap) &&
  (decodeOptStackObjects raw.stackObjectsBytes raw.stkObjGcbits).elim false
    (beqStackObjects · m.stackObjects)

/-! ## PC-Range Lookups -/

/-- Find the first `PcRange` in `ranges` containing `off` (`startOff ≤ off < endOff`). -/
@[expose] def lookupPcRange : List PcRange → Nat → Option PcRange
  | [], _ => none
  | r :: rs, off =>
    if Nat.ble r.startOff off && Nat.blt off r.endOff then some r
    else lookupPcRange rs off

/-- Look up `(val, startOff)` for `off` in `ranges`. -/
@[expose] def lookupPcValWithStart (ranges : List PcRange) (off : Nat) : Option (Int × Nat) :=
  (lookupPcRange ranges off).map (fun r => (r.val, r.startOff))

/-- Look up `val` for `off` in `ranges`. -/
@[expose] def lookupPcVal (ranges : List PcRange) (off : Nat) : Option Int :=
  (lookupPcRange ranges off).map PcRange.val

/-- Look up `(val, startOff)` for a `PCDATA` table, returning `(-1, 0)` when the table is absent
    (`[]`, matching `runtime.pcvalue` when `off == 0`), and failing closed (`none`) when a
    non-empty table does not cover `off`. -/
@[expose] def lookupPcDataWithStart : List PcRange → Nat → Option (Int × Nat)
  | [], _ => some (-1, 0)
  | r :: rs, off => lookupPcValWithStart (r :: rs) off

/-- Look up `val` for a `PCDATA` table (`-1` when absent, `none` if non-empty and uncovered). -/
@[expose] def lookupPcData (ranges : List PcRange) (off : Nat) : Option Int :=
  (lookupPcDataWithStart ranges off).map Prod.fst

end

/-! ## Soundness Proofs -/

private theorem beqBytes_eq {a b : List UInt8} (h : beqBytes a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqBytes] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [beqBytes] at h
    | cons y ys =>
      simp only [beqBytes, Bool.and_eq_true, Nat.beq_eq] at h
      have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.1)
      rw [hxy, ih h.2]

private theorem pcRange_beq_eq {a b : PcRange} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [PcRange.beq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

private theorem beqPcRanges_eq {a b : List PcRange} (h : beqPcRanges a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqPcRanges] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [beqPcRanges] at h
    | cons y ys =>
      simp only [beqPcRanges, Bool.and_eq_true] at h
      rw [pcRange_beq_eq h.1, ih h.2]

private theorem stackMap_beq_eq {a b : StackMap} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [StackMap.beq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, hb⟩
  rw [beqBytes_eq hb]

private theorem beqOptStackMap_eq {a b : Option StackMap} (h : beqOptStackMap a b = true) :
    a = b := by
  cases a <;> cases b <;> simp only [beqOptStackMap, Bool.false_eq_true] at h
  · rfl
  · exact congrArg some (stackMap_beq_eq h)

private theorem stackObjectRecord_beq_eq {a b : StackObjectRecord} (h : a.beq b = true) :
    a = b := by
  cases a; cases b
  simp only [StackObjectRecord.beq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩
  rw [beqBytes_eq hb]

public theorem beqStackObjects_eq {a b : List StackObjectRecord}
    (h : beqStackObjects a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [beqStackObjects] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [beqStackObjects] at h
    | cons y ys =>
      simp only [beqStackObjects, Bool.and_eq_true] at h
      rw [stackObjectRecord_beq_eq h.1, ih h.2]

private theorem opt_elim_beq {α : Type} {o : Option α} {target : α} {eqb : α → α → Bool}
    (heq : ∀ {x y}, eqb x y = true → x = y)
    (h : o.elim false (eqb · target) = true) : o = some target := by
  cases o with
  | none => simp [Option.elim] at h
  | some x =>
    simp only [Option.elim] at h
    exact congrArg some (heq h)

/-- Soundness of `checkPclnBytes`: every decoded table in `m` equals the exact result of decoding
    the corresponding raw byte slice in `raw`. -/
public theorem checkPclnBytes_sound {raw : RawGoFuncBytes} {m : DecodedGoFuncMeta}
    (h : checkPclnBytes raw m = true) :
    decodePctab raw.pcspBytes = some m.pcsp ∧
    decodePctab raw.unsafePointBytes = some m.unsafePoint ∧
    decodePctab raw.stackMapIdxBytes = some m.stackMapIdx ∧
    decodeOptStackMap raw.argsMapBytes = some m.argsMap ∧
    decodeOptStackMap raw.localsMapBytes = some m.localsMap ∧
    decodeOptStackObjects raw.stackObjectsBytes raw.stkObjGcbits = some m.stackObjects := by
  simp only [checkPclnBytes, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨opt_elim_beq beqPcRanges_eq h1,
         opt_elim_beq beqPcRanges_eq h2,
         opt_elim_beq beqPcRanges_eq h3,
         opt_elim_beq beqOptStackMap_eq h4,
         opt_elim_beq beqOptStackMap_eq h5,
         opt_elim_beq beqStackObjects_eq h6⟩

/-- Every `StackMap` produced by `decodeStackMap` satisfies `StackMap.wf`. -/
public theorem decodeStackMap_wf {bs : List UInt8} {sm : StackMap}
    (h : decodeStackMap bs = some sm) : sm.wf = true := by
  unfold decodeStackMap at h
  cases h1 : readI32LE bs with
  | none => simp [h1] at h
  | some pn =>
    simp only [h1, Option.bind_some] at h
    cases h2 : readI32LE pn.2 with
    | none => simp [h2] at h
    | some pnb =>
      simp only [h2, Option.bind_some] at h
      split at h
      · split at h
        · rename_i hlen
          cases h
          exact hlen
        · cases h
      · cases h

private theorem decodeStackObjectsAux_wf {k : Nat} {bs : List UInt8}
    {gcbs : List (List UInt8)} {acc out : List StackObjectRecord}
    (hacc : ∀ r ∈ acc, r.wf = true)
    (h : decodeStackObjectsAux k bs gcbs acc = some out) :
    ∀ r ∈ out, r.wf = true := by
  induction k generalizing bs gcbs acc with
  | zero =>
    cases bs <;> cases gcbs <;> simp only [decodeStackObjectsAux, reduceCtorEq, Option.some.injEq] at h
    subst h
    intro r hr
    exact hacc r (List.mem_reverse.mp hr)
  | succ k ih =>
    cases gcbs with
    | nil => simp [decodeStackObjectsAux] at h
    | cons gcb rest =>
      unfold decodeStackObjectsAux at h
      cases h1 : readI32LE bs <;> simp only [h1, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rename_i pOff
      cases h2 : readI32LE pOff.2 <;> simp only [h2, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rename_i pSz
      cases h3 : readI32LE pSz.2 <;> simp only [h3, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      rename_i pPb
      cases h4 : readU32LE pPb.2 <;> simp only [h4, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      split at h
      · split at h
        · rename_i hwf
          apply ih _ h
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact hwf
          · exact hacc r hmem
        · cases h
      · cases h

/-- Every `StackObjectRecord` produced by `decodeStackObjects` satisfies `StackObjectRecord.wf`. -/
public theorem decodeStackObjects_wf {bs : List UInt8} {gcbs : List (List UInt8)}
    {out : List StackObjectRecord} (h : decodeStackObjects bs gcbs = some out) :
    ∀ r ∈ out, r.wf = true := by
  unfold decodeStackObjects at h
  cases h1 : readU64LE bs with
  | none => simp [h1] at h
  | some pc =>
    simp only [h1, Option.bind_some] at h
    split at h
    · exact decodeStackObjectsAux_wf (by simp) h
    · cases h

/-- Specification of `lookupPcRange`. -/
public theorem lookupPcRange_spec {ranges : List PcRange} {off : Nat} {r : PcRange}
    (h : lookupPcRange ranges off = some r) :
    r ∈ ranges ∧ r.startOff ≤ off ∧ off < r.endOff := by
  induction ranges with
  | nil => simp [lookupPcRange] at h
  | cons hd tl ih =>
    simp only [lookupPcRange] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      cases h
      exact ⟨List.mem_cons_self, hc.1, hc.2⟩
    · rcases ih h with ⟨hmem, hlo, hhi⟩
      exact ⟨List.mem_cons_of_mem _ hmem, hlo, hhi⟩

/-- Specification of `lookupPcValWithStart`. -/
public theorem lookupPcValWithStart_spec {ranges : List PcRange} {off : Nat} {v : Int} {s : Nat}
    (h : lookupPcValWithStart ranges off = some (v, s)) :
    ∃ r ∈ ranges, r.startOff = s ∧ r.startOff ≤ off ∧ off < r.endOff ∧ r.val = v := by
  unfold lookupPcValWithStart at h
  cases hr : lookupPcRange ranges off with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases lookupPcRange_spec hr with ⟨hmem, hlo, hhi⟩
    exact ⟨r, hmem, h.2, hlo, hhi, h.1⟩

/-- Specification of `lookupPcVal`. -/
public theorem lookupPcVal_spec {ranges : List PcRange} {off : Nat} {v : Int}
    (h : lookupPcVal ranges off = some v) :
    ∃ r ∈ ranges, r.startOff ≤ off ∧ off < r.endOff ∧ r.val = v := by
  unfold lookupPcVal at h
  cases hr : lookupPcRange ranges off with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    rcases lookupPcRange_spec hr with ⟨hmem, hlo, hhi⟩
    exact ⟨r, hmem, hlo, hhi, h⟩

/-- Specification of `lookupPcDataWithStart`. -/
public theorem lookupPcDataWithStart_spec {ranges : List PcRange} {off : Nat} {v : Int} {s : Nat}
    (h : lookupPcDataWithStart ranges off = some (v, s)) :
    (ranges = [] ∧ v = -1 ∧ s = 0) ∨
    (∃ r ∈ ranges, r.startOff = s ∧ r.startOff ≤ off ∧ off < r.endOff ∧ r.val = v) := by
  cases ranges with
  | nil =>
    simp only [lookupPcDataWithStart, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  | cons hd tl =>
    exact Or.inr (lookupPcValWithStart_spec h)

end ProofLib.Arm64.Go
