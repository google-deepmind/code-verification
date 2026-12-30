/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalEvex

/-!
# x86-64 EVEX / AVX-512 Permute, Shuffle, Broadcast, Lane-Transfer, & Compress/Expand Semantics (`X86.Trusted.ISA.EvalEvexPerm`)

Defines pure 512-bit cross-lane permute/align/shuffle kernels (`computeEvexPerm`, `computeEvexPerm2`,
`computeEvexShufi`, `computeEvexAlign`, `computeEvexPermqImm`) and execution evaluators for EVEX
broadcasts (`VPBROADCAST*`, `VBROADCASTI*`), lane extract/insert (`VEXTRACTI*`, `VINSERTI*`), and
sparse compress/expand (`VPCOMPRESSB/W/D/Q`, `VPEXPANDB/W/D/Q`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Pure Cross-Lane Permute, Align, & Shuffle Kernels -/

/-- Single-table EVEX permute (`VPERMB`/`W`/`D`/`Q`): selects lane `idx[j] mod nLanes` from `table`. -/
def computeEvexPerm (sz : SseElemSize) (w : VecWidth) (idx table : BitVec 512) : BitVec 512 :=
  let nLanes := w.bytes / sz.bytes
  let eb := sz.bits
  packLanes512 eb (fun j =>
    let sel := (zmmLane idx eb j).toNat % nLanes
    zmmLane table eb sel) nLanes 0#512

/-- Two-table EVEX permute (`VPERMT2*` when `isIndexDst = false`, `VPERMI2*` when `isIndexDst = true`). -/
def computeEvexPerm2 (isIndexDst : Bool) (sz : SseElemSize) (w : VecWidth)
    (dstVal src1Val src2Val : BitVec 512) : BitVec 512 :=
  let nLanes := w.bytes / sz.bytes
  let eb := sz.bits
  let idxVec := if isIndexDst then dstVal else src1Val
  let tbl0   := if isIndexDst then src1Val else dstVal
  let tbl1   := src2Val
  packLanes512 eb (fun j =>
    let raw := (zmmLane idxVec eb j).toNat % (2 * nLanes)
    if raw < nLanes then zmmLane tbl0 eb raw else zmmLane tbl1 eb (raw - nLanes)) nLanes 0#512

/-- `VSHUFI32X4` / `VSHUFI64X2` 128-bit lane shuffle (`w = .w256` uses `imm[0]`/`imm[1]`;
    `w = .w512` uses 2-bit pairs `imm[1:0]`, `imm[3:2]`, `imm[5:4]`, `imm[7:6]`). -/
def computeEvexShufi (w : VecWidth) (src1 src2 : BitVec 512) (imm : BitVec 8) : BitVec 512 :=
  match w with
  | .w256 =>
    let lo := zmmLane src1 128 (if imm.getLsbD 0 then 1 else 0)
    let hi := zmmLane src2 128 (if imm.getLsbD 1 then 1 else 0)
    (hi ++ lo).zeroExtend 512
  | .w512 =>
    let l0 := zmmLane src1 128 (imm.extractLsb' 0 2).toNat
    let l1 := zmmLane src1 128 (imm.extractLsb' 2 2).toNat
    let l2 := zmmLane src2 128 (imm.extractLsb' 4 2).toNat
    let l3 := zmmLane src2 128 (imm.extractLsb' 6 2).toNat
    l3 ++ l2 ++ l1 ++ l0
  | .w128 => 0#512

/-- `VALIGND` / `VALIGNQ`: concatenate `src1 ++ src2` (`2*VL` bits) and shift right by `shift` elements. -/
def computeEvexAlign (isQ : Bool) (w : VecWidth) (src1 src2 : BitVec 512) (imm : BitVec 8) :
    BitVec 512 :=
  let eb := if isQ then 64 else 32
  let nLanes := w.bits / eb
  let shift := imm.toNat % nLanes
  packLanes512 eb (fun j =>
    let idx := j + shift
    if idx < nLanes then zmmLane src2 eb idx else zmmLane src1 eb (idx - nLanes)) nLanes 0#512

/-- `VPERMQ` immediate control: permutes 4 qwords within each 256-bit lane independently. -/
def computeEvexPermqImm (w : VecWidth) (src : BitVec 512) (imm : BitVec 8) : BitVec 512 :=
  let perm256 (base : Nat) : BitVec 256 :=
    let q0 := zmmLane src 64 (base + (imm.extractLsb' 0 2).toNat)
    let q1 := zmmLane src 64 (base + (imm.extractLsb' 2 2).toNat)
    let q2 := zmmLane src 64 (base + (imm.extractLsb' 4 2).toNat)
    let q3 := zmmLane src 64 (base + (imm.extractLsb' 6 2).toNat)
    q3 ++ q2 ++ q1 ++ q0
  match w with
  | .w256 => (perm256 0).zeroExtend 512
  | .w512 => perm256 4 ++ perm256 0
  | .w128 => 0#512

/-! ## Broadcast, Lane-Transfer, & Compress/Expand Evaluators -/

/-- Replicate the low `chunkBytes` (`1`, `2`, `4`, `8`, `16`, or `32`) of `v` across `totalBytes`. -/
def broadcastChunk512 (chunkBytes : Nat) (v : BitVec 512) (totalBytes : Nat) : BitVec 512 :=
  let cb := chunkBytes * 8
  let chunk := v.extractLsb' 0 cb
  packLanes512 cb (fun _ => chunk) (totalBytes / chunkBytes) 0#512

/-- Read the `chunkBytes` broadcast source operand for EVEX `VPBROADCAST{B,W,D,Q}` (mem) and
    `VBROADCASTI{32x2,32x4,64x2,32x8,64x4}` (SDM Type E6: memory fault suppression). Each source
    element `i` (`0 ≤ i < chunkBytes / elem.bytes`) is read iff at least one replicated destination
    lane `r * nChunkElems + i` is active under `mask`. -/
def evexReadBroadcastMem {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (totalBytes chunkBytes : Nat)
    (elem : SseElemSize) (mask : EvexMask) (src : ZmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : Except String (BitVec 512) :=
  match src with
  | .reg r => .ok (s.readZmm r)
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if mask.mask == .k0 then
      readMemContig512 s.mem va chunkBytes
    else
      let nChunkElems := chunkBytes / elem.bytes
      let nCopies := totalBytes / chunkBytes
      let eb := elem.bits
      let kVal := s.readKMask mask.mask
      let rec anyCopyActive (i r : Nat) : Bool :=
        if _h : r < nCopies then
          if kVal.getLsbD (r * nChunkElems + i) then true
          else anyCopyActive i (r + 1)
        else false
      termination_by nCopies - r
      let rec go (i : Nat) (acc : BitVec 512) : Except String (BitVec 512) :=
        if _h : i < nChunkElems then
          if anyCopyActive i 0 then
            match readOpSize s.mem elem.toOpSize (va + BitVec.ofNat 64 (i * elem.bytes)) with
            | some v =>
              let lane : BitVec 512 := (v &&& opSizeMask elem.toOpSize).zeroExtend 512 <<< (i * eb)
              go (i + 1) (acc ||| lane)
            | none => .error "#PF: unreadable memory (evex broadcast masked load)"
          else go (i + 1) acc
        else .ok acc
      termination_by nChunkElems - i
      go 0 0#512

/-- Execute EVEX `VPBROADCAST{B,W,D,Q}` (xmm/mem) and `VBROADCASTI{32x2,32x4,64x2,32x8,64x4}`
    (Type E6: per-element memory fault suppression across all replicated destination lanes). -/
def evalEvexBroadcast {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : EvexBroadcastOp)
    (w : VecWidth) (dst : ZmmReg) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexBroadcastEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX broadcast requires AVX-512F/BW/DQ/VL"
  else
    let chunkBytes := op.memBytes
    match evexReadBroadcastMem w.bytes chunkBytes op.maskElem mask src insnLen s with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let bcast := broadcastChunk512 chunkBytes v w.bytes
      let res := applyEvexMask w op.maskElem mask (s.readZmm dst) bcast s
      EvalResult.pure ((writeZmmWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute EVEX GPR-source `VPBROADCAST{B,W,D,Q}` (`7A`/`7B`/`7C`). -/
def evalEvexBroadcastGpr {OsExt VmExt : Type} (sz : SseElemSize) (w : VecWidth) (dst : ZmmReg)
    (src : Reg64) (mask : EvexMask) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !evexBroadcastGprEnabled sz w s.cpu then
    EvalResult.fault s "#UD: EVEX GPR broadcast requires AVX-512F/BW/VL"
  else
    let bcast := broadcastElem512 sz (s.readReg64 src) w.bytes
    let res := applyEvexMask w sz mask (s.readZmm dst) bcast s
    EvalResult.pure ((writeZmmWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute EVEX `VEXTRACTI{32x4,64x2,32x8,64x4}` (`isExtract = true`) and
    `VINSERTI{32x4,64x2,32x8,64x4}` (`isExtract = false`). -/
def evalEvexLaneXfer {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isExtract : Bool)
    (op : EvexLaneXferOp) (w : VecWidth) (dst : ZmmRm) (src1 : ZmmReg) (src2 : ZmmRm)
    (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !evexLaneXferEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX lane extract/insert requires AVX-512F/DQ/VL"
  else
    let subBits := op.subBits
    let subBytes := op.subBytes
    let nChunks := w.bits / subBits
    let sel := if nChunks == 0 then 0 else imm.toNat % nChunks
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    if isExtract then
      let extracted : BitVec 512 := (zmmLane (s.readZmm src1) subBits sel).zeroExtend 512
      match dst with
      | .reg dr =>
        let dstW : VecWidth := if subBytes == 16 then .w128 else .w256
        let res := applyEvexMask dstW op.maskElem mask (s.readZmm dr) extracted s
        EvalResult.pure ((writeZmmWidth dstW dr res s).setRip nextRip)
      | .mem addr =>
        -- Intel SDM Vol. 2A Table 2-45 / Vol. 2C `VEXTRACTI*`: Type E6NF (no fault suppression).
        -- Check full store-range writability unconditionally before writing active lanes.
        let va := evalAddr s addr insnLen
        if !s.mem.canWrite va subBytes then
          EvalResult.fault s "#PF: unwritable memory (evex extract store)"
        else
          match evexWriteMaskedMem subBytes op.maskElem mask false 0#64 addr extracted insnLen s with
          | .error msg => EvalResult.fault s msg
          | .ok m'     => EvalResult.pure ((s.setMem m').setRip nextRip)
    else
      match dst with
      | .mem _ => EvalResult.fault s "#UD: VINSERTI* destination must be a register"
      | .reg dr =>
        match evexReadPartialMem subBytes op.maskElem mask false src2 insnLen s with
        | .error msg => EvalResult.fault s msg
        | .ok v2 =>
          let v1 := readZmmWidth w src1 s
          let subVal := v2.extractLsb' 0 subBits
          let inserted := packLanes512 subBits (fun i =>
            if i == sel then subVal else zmmLane v1 subBits i) nChunks 0#512
          let res := applyEvexMask w op.maskElem mask (s.readZmm dr) inserted s
          EvalResult.pure ((writeZmmWidth w dr res s).setRip nextRip)

/-- Execute `VPCOMPRESS{B,W,D,Q}` (`isCompress = true`) and `VPEXPAND{B,W,D,Q}`
    (`isCompress = false`) with exact SDM contiguous dense memory access and fault suppression
    (`popcount(active_mask) * elemBytes` bytes). -/
def evalEvexCompressExpand {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isCompress : Bool)
    (sz : SseElemSize) (w : VecWidth) (dst src : ZmmRm) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexCompressExpandEnabled sz w s.cpu then
    EvalResult.fault s "#UD: VPCOMPRESS/VPEXPAND requires AVX-512F/VBMI2/VL"
  else
    let nLanes := w.bytes / sz.bytes
    let eb := sz.bits
    let cnt := evexMaskPopcount s mask nLanes
    let totalBytes := cnt * sz.bytes
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    if isCompress then
      match src with
      | .mem _ => EvalResult.fault s "#UD: VPCOMPRESS source must be a register"
      | .reg sr =>
        let srcVal := readZmmWidth w sr s
        -- Gather active elements densely in lane order.
        let rec gather (j k : Nat) (acc : BitVec 512) : BitVec 512 :=
          if _h : j < nLanes then
            if evexMaskBit s mask j then
              let lane : BitVec 512 := (zmmLane srcVal eb j).zeroExtend 512 <<< (k * eb)
              gather (j + 1) (k + 1) (acc ||| lane)
            else gather (j + 1) k acc
          else acc
        termination_by nLanes - j
        let dense := gather 0 0 0#512
        match dst with
        | .reg dr =>
          let oldDst := s.readZmm dr
          let res := packLanes512 eb (fun i =>
            if i < cnt then zmmLane dense eb i
            else if mask.zeroing then BitVec.ofNat eb 0
            else zmmLane oldDst eb i) nLanes 0#512
          EvalResult.pure ((writeZmmWidth w dr res s).setRip nextRip)
        | .mem addr =>
          if totalBytes == 0 then
            EvalResult.pure (s.setRip nextRip)
          else
            let va := evalAddr s addr insnLen
            if !s.mem.canWrite va totalBytes then
              EvalResult.fault s "#PF: unwritable memory (vpcompress)"
            else
              let rec writeDense (k : Nat) (mem : AsmCore.Mem VmExt) : AsmCore.Mem VmExt :=
                if _h : k < cnt then
                  let laneVal : BitVec 64 := (zmmLane dense eb k).zeroExtend 64
                  match writeOpSize mem sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes)) laneVal with
                  | some m' => writeDense (k + 1) m'
                  | none    => mem
                else mem
              termination_by cnt - k
              EvalResult.pure ((s.setMem (writeDense 0 s.mem)).setRip nextRip)
    else
      match dst with
      | .mem _ => EvalResult.fault s "#UD: VPEXPAND destination must be a register"
      | .reg dr =>
        let denseRes : Except String (BitVec 512) :=
          match src with
          | .reg sr => .ok (readZmmWidth w sr s)
          | .mem addr =>
            if totalBytes == 0 then .ok 0#512
            else
              let va := evalAddr s addr insnLen
              if !s.mem.canRead va totalBytes then
                .error "#PF: unreadable memory (vpexpand)"
              else
                let rec readDense (k : Nat) (acc : BitVec 512) : BitVec 512 :=
                  if _h : k < cnt then
                    match readOpSize s.mem sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes)) with
                    | some v =>
                      let lane : BitVec 512 := (v &&& opSizeMask sz.toOpSize).zeroExtend 512 <<< (k * eb)
                      readDense (k + 1) (acc ||| lane)
                    | none => acc
                  else acc
                termination_by cnt - k
                .ok (readDense 0 0#512)
        match denseRes with
        | .error msg => EvalResult.fault s msg
        | .ok dense =>
          let oldDst := s.readZmm dr
          let rec scatter (j k : Nat) (acc : BitVec 512) : BitVec 512 :=
            if _h : j < nLanes then
              if evexMaskBit s mask j then
                let lane : BitVec 512 := (zmmLane dense eb k).zeroExtend 512 <<< (j * eb)
                scatter (j + 1) (k + 1) (acc ||| lane)
              else
                let lane : BitVec 512 :=
                  if mask.zeroing then 0#512
                  else (zmmLane oldDst eb j).zeroExtend 512 <<< (j * eb)
                scatter (j + 1) k (acc ||| lane)
            else acc
          termination_by nLanes - j
          let res := scatter 0 0 0#512
          EvalResult.pure ((writeZmmWidth w dr res s).setRip nextRip)

end X86
