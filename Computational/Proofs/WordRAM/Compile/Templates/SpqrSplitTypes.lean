/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import

/-!
# Shared Flat State Machine & Heap Contract for `spqrStateSplit` (lane L1)

Untrusted. Shared pure slice-indexed representation `FlatPqState`, tail-recursive byte-cursor
parser `spqrMStep` / `spqrMRun`, and Word-RAM heap postcondition `SpqrParsePost` decoupling the
three parallel proofs for `AtomicPureOp.spqrStateSplit`:

1. `SpqrSplitPure`: pure equivalence between `spqrSplitEval bs` and `spqrMRun bs`.
2. `SpqrStateParse`: macro-free Word-RAM `prost` parser executing `spqrMRun bs` into `SpqrParsePost`.
3. `SpqrStateSplitOut`: macro-free Word-RAM serializer (`V1State.encodeRaw.take 64000`) and
   `Option spqrStatePartsT` heap materializer consuming `SpqrParsePost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes

open _root_.MainSecurity (RAMCfg)
open _root_.ReductionDsl (spqrStatePartsT spqrChainT spqrVnToV)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB EpochDirectionPB
  ChainEpochPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeUint32Field encodeUint64Field encodeBoolField
  encodeBytesField encodeRepeatedBytes encodeMessage)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp)

/-! ## 1. Pure slice-indexed flat SPQR state -/

/-- Byte subslice `(bs.drop pos).take len` of the input buffer `bs`. -/
structure SliceRef where
  pos : Nat := 0
  len : Nat := 0
  deriving DecidableEq, Repr, Inhabited

@[expose] def SliceRef.bytes (s : SliceRef) (bs : Bytes) : Bytes :=
  (bs.drop s.pos).take s.len

@[expose] def SliceRef.Valid (s : SliceRef) (n : Nat) : Prop :=
  s.pos + s.len ≤ n

/-- Flat `ChainParamsPB` (`maxJump`, `maxOooKeys` as `< 2^32` naturals). -/
structure FlatParams where
  maxJump : Nat := 0
  maxOoo : Nat := 0
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatParams.Valid (p : FlatParams) : Prop :=
  p.maxJump < 2 ^ 32 ∧ p.maxOoo < 2 ^ 32

@[expose] def FlatParams.toPB (p : FlatParams) : ChainParamsPB :=
  { maxJump := BitVec.ofNat 32 p.maxJump, maxOooKeys := BitVec.ofNat 32 p.maxOoo }

/-- Flat `VersionNegotiationPB`. -/
structure FlatVn where
  present : Nat := 0
  auth : SliceRef := {}
  dir : Nat := 0
  minVer : Nat := 0
  cpPresent : Nat := 0
  cp : FlatParams := {}
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatVn.Valid (vn : FlatVn) (n : Nat) : Prop :=
  vn.present ≤ 1 ∧ vn.auth.Valid n ∧ vn.dir < 2 ^ 32 ∧ vn.minVer < 2 ^ 32 ∧
  vn.cpPresent ≤ 1 ∧ vn.cp.Valid

@[expose] def FlatVn.toOptPB (vn : FlatVn) (bs : Bytes) : Option VersionNegotiationPB :=
  if vn.present = 1 then
    some { authKey := vn.auth.bytes bs
           direction := BitVec.ofNat 32 vn.dir
           minVersion := BitVec.ofNat 32 vn.minVer
           chainParams := if vn.cpPresent = 1 then some vn.cp.toPB else none }
  else none

/-- Flat `Option EpochDirectionPB`. -/
structure FlatDir where
  present : Nat := 0
  ctr : Nat := 0
  next : SliceRef := {}
  prev : SliceRef := {}
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatDir.Valid (d : FlatDir) (n : Nat) : Prop :=
  d.present ≤ 1 ∧ d.ctr < 2 ^ 32 ∧ d.next.Valid n ∧ d.prev.Valid n

@[expose] def FlatDir.toOptPB (d : FlatDir) (bs : Bytes) : Option EpochDirectionPB :=
  if d.present = 1 then
    some { ctr := BitVec.ofNat 32 d.ctr, next := d.next.bytes bs, prev := d.prev.bytes bs }
  else none

/-- Flat `ChainEpochPB` (`(send?, recv?)`). -/
structure FlatLink where
  send : FlatDir := {}
  recv : FlatDir := {}
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatLink.Valid (lk : FlatLink) (n : Nat) : Prop :=
  lk.send.Valid n ∧ lk.recv.Valid n

@[expose] def FlatLink.toPB (lk : FlatLink) (bs : Bytes) : ChainEpochPB :=
  { send := lk.send.toOptPB bs, recv := lk.recv.toOptPB bs }

/-- Flat `Option ChainPB` retaining the first `≤ 4` links required by `spqrChainToV`. -/
structure FlatChain where
  present : Nat := 0
  dir : Nat := 0
  curEpoch : Nat := 0
  nextRoot : SliceRef := {}
  sendEpoch : Nat := 0
  cpPresent : Nat := 0
  cp : FlatParams := {}
  linkCnt : Nat := 0
  lk0 : FlatLink := {}
  lk1 : FlatLink := {}
  lk2 : FlatLink := {}
  lk3 : FlatLink := {}
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatChain.links4 (ch : FlatChain) : List FlatLink :=
  ([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take ch.linkCnt

@[expose] def FlatChain.Valid (ch : FlatChain) (n : Nat) : Prop :=
  ch.present ≤ 1 ∧ ch.dir < 2 ^ 32 ∧ ch.curEpoch < 2 ^ 64 ∧ ch.nextRoot.Valid n ∧
  ch.sendEpoch < 2 ^ 64 ∧ ch.cpPresent ≤ 1 ∧ ch.cp.Valid ∧ ch.linkCnt ≤ 4 ∧
  ch.lk0.Valid n ∧ ch.lk1.Valid n ∧ ch.lk2.Valid n ∧ ch.lk3.Valid n

@[expose] def FlatChain.toOptChainV {ℓ : Nat} {Pt : Type} (ch : FlatChain) (bs : Bytes) :
    Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote :=
  if ch.present = 1 then
    let pb : ChainPB :=
      { direction := BitVec.ofNat 32 ch.dir
        currentEpoch := BitVec.ofNat 64 ch.curEpoch
        links := (ch.links4).map (·.toPB bs)
        nextRoot := ch.nextRoot.bytes bs
        sendEpoch := BitVec.ofNat 64 ch.sendEpoch
        params := if ch.cpPresent = 1 then some ch.cp.toPB else none }
    some (ReductionDsl.spqrChainToV pb)
  else none

/-! ## 2. Uniform 11-variant `V1State` parameterization -/

/-- Highest `bytes` field tag (`2..5`) in `Unchunked.*` for `InnerState` variant `1..11`. -/
@[expose] def v1MaxBytesTag : Nat → Nat
  | 1 | 6 | 11 => 2
  | 3 | 7 => 3
  | 2 | 4 | 5 => 4
  | 8 | 9 | 10 => 5
  | _ => 0

/-- Tag (`2`, or `0` if absent) of `PolynomialEncoder` in `Chunked.*` for variant `1..11`. -/
@[expose] def v1EncTag : Nat → Nat
  | 2 | 3 | 4 | 8 | 9 | 11 => 2
  | _ => 0

/-- Tag (`2` or `3`, or `0` if absent) of `PolynomialDecoder` in `Chunked.*` for variant `1..11`. -/
@[expose] def v1DecTag : Nat → Nat
  | 6 | 7 | 10 => 2
  | 3 | 5 | 8 => 3
  | _ => 0

/-- Uniform flat representation of `Option PqRatchetState.Inner` (`V1State`). -/
structure FlatV1 where
  outerPresent : Nat := 0
  varTag : Nat := 0
  ucPresent : Nat := 0
  ucEpoch : Nat := 0
  authPresent : Nat := 0
  authRoot : SliceRef := {}
  authMac : SliceRef := {}
  b3 : SliceRef := {}
  b4 : SliceRef := {}
  b5 : SliceRef := {}
  encPresent : Nat := 0
  encIdx : Nat := 0
  encPts : List SliceRef := []
  encPolys : List SliceRef := []
  decPresent : Nat := 0
  decPtsNeeded : Nat := 0
  decPolys : Nat := 0
  decPts : List SliceRef := []
  decIsComplete : Nat := 0
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatV1.Valid (v : FlatV1) (n : Nat) : Prop :=
  v.outerPresent ≤ 1 ∧ v.varTag ≤ 11 ∧
  (v.varTag = 0 → v.ucPresent = 0 ∧ v.encPresent = 0 ∧ v.decPresent = 0) ∧
  v.ucPresent ≤ 1 ∧ v.ucEpoch < 2 ^ 64 ∧
  v.authPresent ≤ 1 ∧ v.authRoot.Valid n ∧ v.authMac.Valid n ∧
  v.b3.Valid n ∧ v.b4.Valid n ∧ v.b5.Valid n ∧
  (v1MaxBytesTag v.varTag < 3 → v.b3.len = 0) ∧
  (v1MaxBytesTag v.varTag < 4 → v.b4.len = 0) ∧
  (v1MaxBytesTag v.varTag < 5 → v.b5.len = 0) ∧
  v.encPresent ≤ 1 ∧ (v1EncTag v.varTag = 0 → v.encPresent = 0) ∧ v.encIdx < 2 ^ 32 ∧
  (∀ s ∈ v.encPts, s.Valid n) ∧ (∀ s ∈ v.encPolys, s.Valid n) ∧
  v.decPresent ≤ 1 ∧ (v1DecTag v.varTag = 0 → v.decPresent = 0) ∧
  v.decPtsNeeded < 2 ^ 32 ∧ v.decPolys < 2 ^ 32 ∧
  (∀ s ∈ v.decPts, s.Valid n) ∧ v.decIsComplete ≤ 1 ∧
  v.encPts.length + v.encPolys.length + v.decPts.length ≤ n ∧
  (v.encPts.map SliceRef.len).sum + (v.encPolys.map SliceRef.len).sum +
    (v.decPts.map SliceRef.len).sum ≤ n

/-- Uniform `V1State.encodeRaw` serializer on `FlatV1`. -/
@[expose] def FlatV1.encodeRawBytes (v : FlatV1) (bs : Bytes) : Bytes :=
  if v.varTag = 0 then []
  else
    let authRaw :=
      encodeBytesField 1#32 (v.authRoot.bytes bs) ++
      encodeBytesField 2#32 (v.authMac.bytes bs)
    let ucRaw :=
      encodeUint64Field 1#32 (BitVec.ofNat 64 v.ucEpoch) ++
      (if v.authPresent = 1 then encodeMessage id 2#32 authRaw else []) ++
      encodeBytesField 3#32 (v.b3.bytes bs) ++
      encodeBytesField 4#32 (v.b4.bytes bs) ++
      encodeBytesField 5#32 (v.b5.bytes bs)
    let encRaw :=
      encodeUint32Field 1#32 (BitVec.ofNat 32 v.encIdx) ++
      encodeRepeatedBytes 2#32 (v.encPts.map (·.bytes bs)) ++
      encodeRepeatedBytes 3#32 (v.encPolys.map (·.bytes bs))
    let decRaw :=
      encodeUint32Field 1#32 (BitVec.ofNat 32 v.decPtsNeeded) ++
      encodeUint32Field 2#32 (BitVec.ofNat 32 v.decPolys) ++
      encodeRepeatedBytes 3#32 (v.decPts.map (·.bytes bs)) ++
      encodeBoolField 4#32 (decide (v.decIsComplete = 1))
    let chunkedRaw :=
      (if v.ucPresent = 1 then encodeMessage id 1#32 ucRaw else []) ++
      (if v.encPresent = 1 then encodeMessage id (BitVec.ofNat 32 (v1EncTag v.varTag)) encRaw else []) ++
      (if v.decPresent = 1 then encodeMessage id (BitVec.ofNat 32 (v1DecTag v.varTag)) decRaw else [])
    encodeMessage id (BitVec.ofNat 32 v.varTag) chunkedRaw

@[expose] def FlatV1.toOptBytes (v : FlatV1) (bs : Bytes) : Option Bytes :=
  if v.outerPresent = 1 then some ((v.encodeRawBytes bs).take 64000) else none

/-- Complete flat parsed `PqRatchetState`. -/
structure FlatPqState where
  vn : FlatVn := {}
  ch : FlatChain := {}
  v1 : FlatV1 := {}
  deriving DecidableEq, Repr, Inhabited

@[expose] def FlatPqState.Valid (st : FlatPqState) (n : Nat) : Prop :=
  st.vn.Valid n ∧ st.ch.Valid n ∧ st.v1.Valid n

/-- Pure output value `(spqrStatePartsT).denote` reconstructed from `FlatPqState`. -/
@[expose] def FlatPqState.toParts {ℓ : Nat} {Pt : Type} (st : FlatPqState) (bs : Bytes) :
    (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote :=
  (st.v1.toOptBytes bs, ((st.vn.toOptPB bs).map spqrVnToV, st.ch.toOptChainV bs))

/-! ## 3. Slot-indexed flat state & tail-recursive byte-cursor state machine `spqrMStep` / `spqrMRun` -/

@[expose] def readDirAt (slots : Nat → Nat) (base : Nat) : FlatDir :=
  { present := slots base
    ctr := slots (base + 1)
    next := ⟨slots (base + 2), slots (base + 3)⟩
    prev := ⟨slots (base + 4), slots (base + 5)⟩ }

@[expose] def readLinkAt (slots : Nat → Nat) (base : Nat) : FlatLink :=
  { send := readDirAt slots base, recv := readDirAt slots (base + 6) }

/-- Project slots `1 .. 103` and reverse slice lists into `FlatPqState`. -/
@[expose] def slotsToFlat (slots : Nat → Nat)
    (encPtsRev encPolysRev decPtsRev : List SliceRef) : FlatPqState :=
  { vn :=
      { present := slots 1
        auth := ⟨slots 2, slots 3⟩
        dir := slots 4
        minVer := slots 5
        cpPresent := slots 6
        cp := ⟨slots 7, slots 8⟩ }
    ch :=
      { present := slots 10
        dir := slots 11
        curEpoch := slots 12
        nextRoot := ⟨slots 13, slots 14⟩
        sendEpoch := slots 15
        cpPresent := slots 16
        cp := ⟨slots 17, slots 18⟩
        linkCnt := slots 19
        lk0 := readLinkAt slots 20
        lk1 := readLinkAt slots 32
        lk2 := readLinkAt slots 44
        lk3 := readLinkAt slots 56 }
    v1 :=
      { outerPresent := slots 80
        varTag := slots 81
        ucPresent := slots 82
        ucEpoch := slots 83
        authPresent := slots 84
        authRoot := ⟨slots 85, slots 86⟩
        authMac := ⟨slots 87, slots 88⟩
        b3 := ⟨slots 89, slots 90⟩
        b4 := ⟨slots 91, slots 92⟩
        b5 := ⟨slots 93, slots 94⟩
        encPresent := slots 95
        encIdx := slots 96
        encPts := encPtsRev.reverse
        encPolys := encPolysRev.reverse
        decPresent := slots 99
        decPtsNeeded := slots 100
        decPolys := slots 101
        decPts := decPtsRev.reverse
        decIsComplete := slots 103 } }

@[expose] def setSlot (slots : Nat → Nat) (k v : Nat) : Nat → Nat :=
  Function.update slots k v

@[expose] def clearRange (slots : Nat → Nat) (lo cnt : Nat) : Nat → Nat :=
  fun k => if lo ≤ k ∧ k < lo + cnt then 0 else slots k

/-- Pure parser state mirroring the RAM scratch frame and stacks.
Contexts `ctx`:
- `0`: `PqRatchetState` (`Top`), `1`: `VersionNegotiationPB`, `2`: `ChainPB`, `3`: `V1State`,
- `4`: `VN.chainParams`, `5`: `Chain.params`, `6`: `ChainEpochPB` (`curLinkIdx ∈ 0..4`),
- `7`: `V1State.Chunked.*`, `8`: `Link.send`, `9`: `Link.recv`,
- `10`: `V1State.Unchunked.*`, `11`: `PolynomialEncoder`, `12`: `PolynomialDecoder`,
- `13`: `ProtoAuthenticator`.
Modes `mode`:
- `0`: key, `1`: skip varint, `2`: skip lenDelim, `3`: enter submsg (`target`),
- `4`: u32/i32 (`slots[target]`), `5`: u64 (`slots[target]`), `6`: bool (`slots[target]`),
- `7`: bytes slice (`slots[target..target+1]`), `8`: repeated bytes (`target ∈ {0=encPts, 1=encPolys, 2=decPts}`). -/
structure SpqrMState where
  pos         : Nat := 0
  curEnd      : Nat := 0
  ctx         : Nat := 0
  msgDepth    : Nat := 0
  msgStk      : List (Nat × Nat) := []
  grpDepth    : Nat := 0
  grpStk      : List Nat := []
  mode        : Nat := 0
  target      : Nat := 0
  nextVarTag  : Nat := 0
  curLinkIdx  : Nat := 0
  acc         : Nat := 0
  shift       : Nat := 0
  err         : Nat := 0
  slots       : Nat → Nat := fun _ => 0
  encPtsRev   : List SliceRef := []
  encPolysRev : List SliceRef := []
  decPtsRev   : List SliceRef := []

@[expose] def spqrMInit (topEnd : Nat) : SpqrMState :=
  { curEnd := topEnd }

@[expose] def spqrMFail (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  { s with pos := topEnd, curEnd := topEnd, msgDepth := 0, msgStk := [], mode := 0,
           acc := 0, shift := 0, err := 1 }

@[expose] def spqrSkipNonEnd (topEnd p1 tag wt : Nat) (s0 : SpqrMState) : SpqrMState :=
  if wt = 0 then { s0 with mode := 1 }
  else if wt = 2 then { s0 with mode := 2 }
  else if wt = 3 then { s0 with grpDepth := s0.grpDepth + 1, grpStk := tag :: s0.grpStk }
  else if wt = 5 then
    if s0.curEnd - p1 < 4 then spqrMFail topEnd s0 else { s0 with pos := p1 + 4 }
  else
    if s0.curEnd - p1 < 8 then spqrMFail topEnd s0 else { s0 with pos := p1 + 8 }

/-- Enter submessage `nextCtx` on payload `[p1, p1 + val)` after `val ≤ s0.curEnd - p1` holds. -/
@[expose] def spqrEnterSub (p1 val : Nat) (s0 : SpqrMState) : SpqrMState :=
  let nextCtx := s0.target
  let stk' := (s0.ctx, s0.curEnd) :: s0.msgStk
  let sBase := { s0 with pos := p1, curEnd := p1 + val, ctx := nextCtx,
                         msgDepth := s0.msgDepth + 1, msgStk := stk' }
  if nextCtx = 1 then { sBase with slots := setSlot s0.slots 1 1 }
  else if nextCtx = 2 then { sBase with slots := setSlot s0.slots 10 1 }
  else if nextCtx = 3 then { sBase with slots := setSlot s0.slots 80 1 }
  else if nextCtx = 4 then { sBase with slots := setSlot s0.slots 6 1 }
  else if nextCtx = 5 then { sBase with slots := setSlot s0.slots 16 1 }
  else if nextCtx = 6 then
    let cnt := s0.slots 19
    let idx := if cnt < 4 then cnt else 4
    let cnt' := if cnt < 4 then cnt + 1 else 4
    let sl1 := clearRange (setSlot s0.slots 19 cnt') (20 + 12 * idx) 12
    { sBase with curLinkIdx := idx, slots := sl1 }
  else if nextCtx = 7 then
    if s0.slots 81 = s0.nextVarTag then sBase
    else
      let sl1 := setSlot (clearRange s0.slots 82 22) 81 s0.nextVarTag
      { sBase with slots := sl1, encPtsRev := [], encPolysRev := [], decPtsRev := [] }
  else if nextCtx = 8 then
    { sBase with slots := setSlot s0.slots (20 + 12 * s0.curLinkIdx) 1 }
  else if nextCtx = 9 then
    { sBase with slots := setSlot s0.slots (26 + 12 * s0.curLinkIdx) 1 }
  else if nextCtx = 10 then { sBase with slots := setSlot s0.slots 82 1 }
  else if nextCtx = 11 then { sBase with slots := setSlot s0.slots 95 1 }
  else if nextCtx = 12 then { sBase with slots := setSlot s0.slots 99 1 }
  else { sBase with slots := setSlot s0.slots 84 1 }

@[expose] def spqrFinishVal (topEnd p1 val : Nat) (s : SpqrMState) : SpqrMState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if s.mode = 1 then s0
  else if s.mode = 4 then { s0 with slots := setSlot s0.slots s.target (val % 2 ^ 32) }
  else if s.mode = 5 then { s0 with slots := setSlot s0.slots s.target val }
  else if s.mode = 6 then { s0 with slots := setSlot s0.slots s.target (if val = 0 then 0 else 1) }
  else
    if s0.curEnd - p1 < val then spqrMFail topEnd s0
    else if s.mode = 2 then { s0 with pos := p1 + val }
    else if s.mode = 3 then spqrEnterSub p1 val s0
    else if s.mode = 7 then
      let sl1 := setSlot (setSlot s0.slots s.target p1) (s.target + 1) val
      { s0 with pos := p1 + val, slots := sl1 }
    else
      let sl : SliceRef := ⟨p1, val⟩
      if s.target = 0 then { s0 with pos := p1 + val, encPtsRev := sl :: s0.encPtsRev }
      else if s.target = 1 then { s0 with pos := p1 + val, encPolysRev := sl :: s0.encPolysRev }
      else { s0 with pos := p1 + val, decPtsRev := sl :: s0.decPtsRev }

/-- Dispatch `(tag, wt)` inside schema context `s0.ctx` when `grpDepth = 0`. -/
@[expose] def spqrDispatchSchema (topEnd p1 tag wt : Nat) (s0 : SpqrMState) : SpqrMState :=
  let skip :=
    if wt = 4 then spqrMFail topEnd s0
    else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
    else spqrSkipNonEnd topEnd p1 tag wt s0
  let reqVar (m tgt : Nat) := if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0
  let reqLen (m tgt : Nat) := if wt = 2 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0
  if s0.ctx = 0 then -- Top: 1=VN, 2=Chain, 3=V1
    if tag = 1 then reqLen 3 1
    else if tag = 2 then reqLen 3 2
    else if tag = 3 then reqLen 3 3
    else skip
  else if s0.ctx = 1 then -- VN: 1=auth(bytes), 2=dir(i32), 3=minVer(i32), 4=cp(msg)
    if tag = 1 then reqLen 7 2
    else if tag = 2 then reqVar 4 4
    else if tag = 3 then reqVar 4 5
    else if tag = 4 then reqLen 3 4
    else skip
  else if s0.ctx = 2 then -- Chain: 1=dir, 2=curEp(u64), 3=links(msg), 4=nextRoot(bytes), 5=sendEp(u64), 6=cp(msg)
    if tag = 1 then reqVar 4 11
    else if tag = 2 then reqVar 5 12
    else if tag = 3 then reqLen 3 6
    else if tag = 4 then reqLen 7 13
    else if tag = 5 then reqVar 5 15
    else if tag = 6 then reqLen 3 5
    else skip
  else if s0.ctx = 3 then -- V1State: tags 1..11 -> Chunked
    if 1 ≤ tag ∧ tag ≤ 11 then
      if wt = 2 then { s0 with mode := 3, target := 7, nextVarTag := tag }
      else spqrMFail topEnd s0
    else skip
  else if s0.ctx = 4 then -- VN ChainParams: 1=maxJump, 2=maxOoo
    if tag = 1 then reqVar 4 7
    else if tag = 2 then reqVar 4 8
    else skip
  else if s0.ctx = 5 then -- Chain ChainParams: 1=maxJump, 2=maxOoo
    if tag = 1 then reqVar 4 17
    else if tag = 2 then reqVar 4 18
    else skip
  else if s0.ctx = 6 then -- ChainEpochPB: 1=send, 2=recv
    if tag = 1 then reqLen 3 8
    else if tag = 2 then reqLen 3 9
    else skip
  else if s0.ctx = 7 then -- Chunked.*: 1=uc, encTag=PolyEnc, decTag=PolyDec
    let vt := s0.slots 81
    if tag = 1 then reqLen 3 10
    else if v1EncTag vt ≠ 0 ∧ tag = v1EncTag vt then reqLen 3 11
    else if v1DecTag vt ≠ 0 ∧ tag = v1DecTag vt then reqLen 3 12
    else skip
  else if s0.ctx = 8 then -- SendDir at 20 + 12 * curLinkIdx
    let b := 20 + 12 * s0.curLinkIdx
    if tag = 1 then reqVar 4 (b + 1)
    else if tag = 2 then reqLen 7 (b + 2)
    else if tag = 3 then reqLen 7 (b + 4)
    else skip
  else if s0.ctx = 9 then -- RecvDir at 26 + 12 * curLinkIdx
    let b := 26 + 12 * s0.curLinkIdx
    if tag = 1 then reqVar 4 (b + 1)
    else if tag = 2 then reqLen 7 (b + 2)
    else if tag = 3 then reqLen 7 (b + 4)
    else skip
  else if s0.ctx = 10 then -- Unchunked.*: 1=epoch(u64), 2=auth(msg), 3..maxB=bytes
    let mb := v1MaxBytesTag (s0.slots 81)
    if tag = 1 then reqVar 5 83
    else if tag = 2 then reqLen 3 13
    else if tag = 3 ∧ 3 ≤ mb then reqLen 7 89
    else if tag = 4 ∧ 4 ≤ mb then reqLen 7 91
    else if tag = 5 ∧ 5 ≤ mb then reqLen 7 93
    else skip
  else if s0.ctx = 11 then -- PolynomialEncoder: 1=idx(u32), 2=pts(rep), 3=polys(rep)
    if tag = 1 then reqVar 4 96
    else if tag = 2 then reqLen 8 0
    else if tag = 3 then reqLen 8 1
    else skip
  else if s0.ctx = 12 then -- PolynomialDecoder: 1=ptsNeeded, 2=polys, 3=pts(rep), 4=isComplete(bool)
    if tag = 1 then reqVar 4 100
    else if tag = 2 then reqVar 4 101
    else if tag = 3 then reqLen 8 2
    else if tag = 4 then reqVar 6 103
    else skip
  else -- ctx = 13: ProtoAuthenticator: 1=rootKey(bytes), 2=macKey(bytes)
    if tag = 1 then reqLen 7 85
    else if tag = 2 then reqLen 7 87
    else skip

@[expose] def spqrFinishKey (topEnd p1 key : Nat) (s : SpqrMState) : SpqrMState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if key < 8 then spqrMFail topEnd s0
  else if 0 < (key >>> 32) then spqrMFail topEnd s0
  else
    let wt := key &&& 7
    let tag := key >>> 3
    if 5 < wt then spqrMFail topEnd s0
    else if s0.grpDepth = 0 then
      spqrDispatchSchema topEnd p1 tag wt s0
    else
      if wt = 4 then
        if tag = s0.grpStk.headD 0 then
          { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
        else spqrMFail topEnd s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
      else spqrSkipNonEnd topEnd p1 tag wt s0

/-- Single step of the SPQR byte-cursor parser (either pops a finished submessage frame when
`pos = curEnd`, or consumes 1 byte at `pos < curEnd`). -/
@[expose] def spqrMStep (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  if s.pos < s.curEnd then
    let b := (bs.getD s.pos 0#8).toNat
    let p1 := s.pos + 1
    if b < 128 then
      if s.shift = 0 then
        if s.mode = 0 then spqrFinishKey topEnd p1 b s
        else spqrFinishVal topEnd p1 b s
      else
        if s.shift = 63 ∧ 1 < b then spqrMFail topEnd s
        else
          let val := s.acc ||| (b <<< s.shift)
          if s.mode = 0 then spqrFinishKey topEnd p1 val s
          else spqrFinishVal topEnd p1 val s
    else
      if s.shift = 63 then spqrMFail topEnd s
      else { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 }
  else
    if s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 then
      let (pCtx, pEnd) := s.msgStk.headD (0, topEnd)
      { s with ctx := pCtx, curEnd := if pEnd ≤ topEnd then pEnd else topEnd,
               msgDepth := s.msgDepth - 1, msgStk := s.msgStk.tail }
    else spqrMFail topEnd s

/-- Potential measure `6 * (topEnd - pos) + msgDepth` strictly decreases on every active step
whenever `msgDepth ≤ 4` and `curEnd ≤ topEnd`. -/
@[expose] def spqrMMeasure (topEnd : Nat) (s : SpqrMState) : Nat :=
  6 * (topEnd - s.pos) + s.msgDepth

/-- Fuel-bounded execution of `spqrMStep` (`6 * bs.length` steps suffice for every input!). -/
@[expose] def spqrMRunAux (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → SpqrMState
  | 0, s => s
  | fuel + 1, s =>
    if s.pos < s.curEnd ∨ 0 < s.msgDepth then
      spqrMRunAux bs topEnd fuel (spqrMStep bs topEnd s)
    else s

/-- Complete pure execution of the flat SPQR parser on `bs`. -/
@[expose] def spqrMDecode (bs : Bytes) : Option FlatPqState :=
  let sf := spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)
  if sf.err = 0 ∧ sf.shift = 0 ∧ sf.mode = 0 ∧ sf.grpDepth = 0 ∧ sf.msgDepth = 0 ∧
      sf.pos = bs.length then
    some (slotsToFlat sf.slots sf.encPtsRev sf.encPolysRev sf.decPtsRev)
  else none

/-! ## 4. Word-RAM heap layout contract (`SpqrParsePost`) between Parser and Materializer -/

/-- Branch register: `1` on `.ok`, `0` on `.error`. -/
abbrev rSpqrOk : Fin numRegs := ⟨11, by decide⟩

/-- Write-once singly-linked list of `SliceRef`s in `[lo, hi)`. -/
@[expose] def SliceChain (mem : Nat → Nat) (lo hi : Nat) : Nat → List SliceRef → Prop
  | ptr, [] => ptr = 0
  | ptr, s :: rest =>
    lo ≤ ptr ∧ ptr + 3 ≤ hi ∧
    mem ptr = s.pos ∧ mem (ptr + 1) = s.len ∧
    SliceChain mem lo hi (mem (ptr + 2)) rest

/-- Fixed scratch layout in `mem[hp .. hp + 103]` + write-once reverse `SliceChain`s in
`[hp + 256, hpDyn)` representing `st : FlatPqState`.
- `hp + 0`: `x + 1` (bit-stream data word base of input `BlobAt w m0 hb hp x (BitCodec.encode bs)`)
- `hp + 1 .. hp + 8`: `FlatVn`
- `hp + 10 .. hp + 19`: `FlatChain` scalars + `linkCnt`
- `hp + 20 .. hp + 67`: `lk0` (`20..31`), `lk1` (`32..43`), `lk2` (`44..55`), `lk3` (`56..67`)
- `hp + 80 .. hp + 103`: `FlatV1` (`mem[hp + 97] = encPtsRevHead`, `mem[hp + 98] = encPolysRevHead`,
  `mem[hp + 102] = decPtsRevHead`). -/
@[expose] def FlatSpqrSlots (mem : Nat → Nat) (hp hpDyn x : Nat) (st : FlatPqState) : Prop :=
  mem hp = x + 1 ∧
  ∃ encPtsRev encPolysRev decPtsRev : List SliceRef,
    slotsToFlat (fun k => mem (hp + k)) encPtsRev encPolysRev decPtsRev = st ∧
    SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) encPtsRev ∧
    SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) encPolysRev ∧
    SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) decPtsRev

/-- Postcondition of `SpqrStateParse` (parameterized by `spqrMDecode bs`) so `SpqrStateParse`
and `SpqrSplitPure` compile 100% independently in parallel! -/
@[expose] def SpqrParseMPost (fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes)
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧
  c'.data.regs regFp = fp ∧
  (∀ a, a < hp → c'.data.mem a = m0 a) ∧
  hp + 256 ≤ c'.data.regs regHp ∧
  c'.data.regs regHp ≤ hp + 256 + 3 * bs.length ∧
  match spqrMDecode bs with
  | none => c'.data.regs rSpqrOk = 0
  | some st =>
    c'.data.regs rSpqrOk = 1 ∧
    FlatSpqrSlots c'.data.mem hp (c'.data.regs regHp) x st

end Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes
