/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import FsPubG, SlotG, WireG, NatLeavesLt, sessQueryMaxSlot, and fsQ appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import TSerI, oneStageGameCodecCode, singlePhaseCodecCode, nwTSerCode, fsPubRTSer, fsRatchetRTSer, and slotRTSer appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import SerNatOKP, initPCN, handlePCN, finishPCN, and nativeRC appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0, fsEMF, fsAdvSampCode, and fsCoinSampCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import sLayPtDesCodeCap and sLayPtDesLenCap appear in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import atomicSignalMsgParseTbl appears in public signatures

/-!
# Concrete Word-RAM Code Bundle & Internal `WFits` for `FsSlice` (`Session/FsCodeDefs`, SC2)

**Not trusted.** Defines the concrete compiler code bundle `fsCompileCodeInst : FsCompileCodeR`
and internal `WFits` predicates (`fsWF_pub`, `fsWF_slot`) for `LinkSlices.FsSlice`:

1. **Tag-indexed `n`-independent internal answer caps & `WFits` (`§1`)**:
   * `fsSlotAnsCap ℓ`: `48 * ℓ + 2 ^ 23` on `.enc`, `9 * ℓ + 2 ^ 12` on `.dec`.
   * `fsPubAnsCap ℓ q`: `2 ^ 12` on `.cs`, `2 ^ 25 * (fsQ q + 1)` on `.cr`,
     `48 * ℓ + 2 ^ 24` on `.tr | .ch`, and `9 * ℓ + 2 ^ 12` on `.dl | .ij`.
   * `fsWF_slot` and `fsWF_pub` (`ValFitsW w` + per-tag bit-length cap + `NatLeavesLt (2 ^ 58)` on
     `FsPubG`).
2. **66-byte `fitBytesN 66` native serializer & 5 `QueryCode` tables (`§2`)**:
   * `wireBytesVec66SerCode` + `wireOtccaChalSerCode` emitting the exact 528-bit `SerializedIdentityKeys`
     prefix of `WireG ℓ` queries alongside `wireSignalHdrT` / `PlainT` / `B 32` / `U64`.
   * Native `QueryCode`s (`fsaeadPubQC`, `slotOtccaQC`, `saltPrfQC`, `wireOtccaQC`, `fsCoinQC`)
     at `RAMMacros.none` using `SessQuerySer`, `pqLenGuardBlk`, `sLayPtDesCode`, and
     `sLayPtDesCodeCap w hw (2 ^ 58 - 1)`.
3. **Bit-exact 1-stage & 2-stage phase codecs and `fsCompileCodeInst` (`§3`)**:
   * `serNatOKP_of_nwTSerCode` (bit-exact `SerNatOKP` for `TSerI` root serializers).
   * `fsRatchetPreBitTSer` (1-bit stage-1 tag `false :: fsRatchetRTSer` / `[true]`), bit-exact
     2-stage `cdPCN`, `resPCN`, `fin2PCN`, `prePCN`, and `nativeRC2` (zero `serPostCode` trailing
     zero-padding and zero `shift1Code`).
   * `fsCompileCodeInst` compiling all 9 re-sampled `fsCostedRedsInst` fields at `B = 35` with
     `< 1024 * n` per-step slopes compatible with both `FsInstSimRW` and `SessionChainInLeafClasses`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMProgram packBits
  wordsFor writeWords)
open ReductionDsl (B BV256 CostedReduction FSAEADTag GameCodec OTCCATag PlainT Sig
  TwoStageCostedReduction Ty U64 atomicFsOps atomicSig fsaeadPubCodec fsaeadPubTargetIface
  fsaeadRatchetCodec saltPrfTargetIface slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface
  wireSignalHdrT)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode rC rD rI rN rONE rSB rX
  rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regLen regOut
  regSt regX serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ unpackWords_writeWords_packBits
  writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit
  rdBit_length)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode nwSerPost nwSerPre serKeepN_regFp_regQ
  serKeepN_regOut_regQ serKeepN_regSt_regQ wrConstSeq wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodLay sessCodTy slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPtDesCode sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer fsaeadPubChalSer regQ_ge13
  saltPrfChalSer sessDomSer sessDomTy sessOpFlat slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sLayPtDesCodeCap sLayPtDesLenCap)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsCoinPadIface
  fsLiftRest1 fsLiftRest2 fsPadIface)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer fsPubQL fsPubQL_adm
  fsPubRTSer fsRatchetQL fsRatchetQL_adm fsRatchetRTSer nwTSerCode nwTSer_serFOK ofNSerI
  oneStageGameCodecCode phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode
  phaseDesCode_length phaseDesLen singlePhaseCodecCode slotQ_adm slotRTSer tserPrefixed
  tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR FsCompileCodeR coinOnlyBaseIfaceR
  fsCoinPadIfaceR fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR saltPrfTargetIfaceR
  slotOtccaTargetIfaceR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP finishPCN handlePCN initPCN
  nativeRC regLen_eq_regQ)

namespace Computational.Proofs.WordRAM.Session.FsCodeDefs

/-! ## 1. Internal `FsSlice` answer caps and `WFits` (`fsWF_slot`, `fsWF_pub`) -/

/-- Per-tag encoded answer bit-length ceiling on `SlotG Pt ℓ` (`n`-independent: `.enc` queries are
capped at `sessSendMaxSlot ℓ = 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16`, and `.dec` returns `Option (Plain ℓ)`). -/
@[expose] def fsSlotAnsCap (ℓ : ℕ) : OTCCATag → ℕ
  | .enc => 48 * ℓ + 2 ^ 23
  | .dec => 9 * ℓ + 2 ^ 12

/-- Per-tag encoded answer bit-length ceiling on `FsPubG Pt ℓ` (`n`-independent across all 6 tags:
`.tr | .ch` ciphertexts are `≤ 48 * ℓ + 2 ^ 24`, `.dl | .ij` return `Option (ReceiveResult (Plain ℓ))`
with index `< 2 ^ 58`, `.cs` returns `Option (BitVec 256 × ℕ)`, and `.cr` returns `≤ 25000 * fsQ q`
skipped keys). -/
@[expose] def fsPubAnsCap (ℓ q : ℕ) : FSAEADTag → ℕ
  | .cs => 2 ^ 12
  | .cr => 2 ^ 25 * (fsQ q + 1)
  | .tr | .ch => 48 * ℓ + 2 ^ 24
  | .dl | .ij => 9 * ℓ + 2 ^ 12

/-- Per-tag encoded answer bit-length ceiling on `WireG ℓ` (`wireAnsBudget ℓ`-compatible: `.enc`
queries have `n`-independent `sessSendMaxSlot` size, while `.dec` echoes `SignalHeader` slices
bounded by `sessQueryMaxSlot ℓ n`). -/
@[expose] def fsWireAnsCap (ℓ n : ℕ) : OTCCATag → ℕ
  | .enc => 48 * ℓ + 2 ^ 22
  | .dec => sessQueryMaxSlot ℓ n + 9 * ℓ + 2 ^ 20

/-- Per-`SessOp` encoded answer bit-length ceiling on `fsCov` primitive calls. Fully
`n`-independent (so `maxForwardJumps` `chainStep`/`deriveMsgKeys` loops incur zero `n`-dependent
cost): `24 * ℓ + 2 ^ 16` on the `Bytes`-producing `.aes256CbcEnc`/`.signalMsgEncode`,
`9 * ℓ + 2 ^ 12` on `.aes256CbcDec` (an `ℓ`-byte vector option), and `2 ^ 12` on all fixed-width
ops. Real answers are shown to fit by `FsSim1Inst.fsCovPrimAns_dflt`/`fsCovPrimAns_simAdv`. -/
@[expose] def fsPrimAnsCap (ℓ _n : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .signalMsgEncode => 24 * ℓ + 2 ^ 16
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | _ => 2 ^ 12

/-- **Internal `WF.slot` invariant (`SlotG Pt ℓ`)** for `FsSlice`: `ValFitsW w` on the decoded DSL
value plus the `n`-independent per-tag `fsSlotAnsCap ℓ` bit-length bound. -/
@[expose] def fsWF_slot (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ w : ℕ)
    (t : (SlotG Pt ℓ).Domain) (y : (SlotG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = (slotOtccaWireBij ℓ Pt).toQ g x),
    ValFitsW w (aEnc ℓ Pt) ((slotOtccaTargetIface ℓ Pt).cod g)
      ((slotOtccaWireBij ℓ Pt).ansBack g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := SlotG Pt ℓ) t).encode y).length ≤
    fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ t).1

/-- **Internal `WF.pub` invariant (`FsPubG Pt ℓ`)** for `FsSlice`: `ValFitsW w` and
`NatLeavesLt (2 ^ 58)` on the decoded DSL value plus the `n`-independent per-tag `fsPubAnsCap ℓ q`
bit-length bound. -/
@[expose] def fsWF_pub (Pt : Type) [BitCodec Pt] [Inhabited Pt] (ℓ w q : ℕ)
    (t : (FsPubG Pt ℓ).Domain) (y : (FsPubG Pt ℓ).Range t) : Prop :=
  (∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
    ValFitsW w (aEnc ℓ Pt) ((fsaeadPubTargetIface ℓ Pt).cod g)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y))) ∧
  ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) t).encode y).length ≤
    fsPubAnsCap ℓ q ((fsaeadPubWireBij ℓ Pt).ofQ t).1 ∧
  (∀ g x (h : t = (fsaeadPubWireBij ℓ Pt).toQ g x),
    NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod g)
      ((fsaeadPubWireBij ℓ Pt).ansBack g x (h ▸ y)))

/-! ## 2. Native `fitBytesN 66` serializer (`WireG ℓ`) and the 5 FS `QueryCode` tables -/

/-- Unrolled `k`-bit copy from `(rN, rSB)` into `(rC, lenR)` (`19 * k` instructions). -/
@[expose] def copyBitsFromBlob (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => []
  | k + 1, o => rdBit rN rSB ++ (putBit rC lenR false (o + 8) ++ copyBitsFromBlob lenR k (o + 19))

theorem copyBitsFromBlob_length (lenR : Fin numRegs) :
    ∀ (k o : Nat), (copyBitsFromBlob lenR k o).length = 19 * k
  | 0, _ => rfl
  | k + 1, o => by
      simp [copyBitsFromBlob, rdBit_length, putBit_length, copyBitsFromBlob_length lenR k]
      omega

/-- One byte step of `wireBytesVec66SerCode` (`255` instructions): if `rSB + 1 < mem[rN - 1]`,
skips the `true` list-cons bit and copies 8 bits of `ad[j]`; otherwise appends 8 `false` bits
(`0#8`); then decrements `rI`. -/
@[expose] def wireByte66Step (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  blobLen ++ [.bin .add rX rSB rONE] ++
    (iteC (.lt rX rD) (o + 3)
      (fun oE => wrConstSeq lenR (List.replicate 8 false) oE)
      (fun oT => .bin .add rSB rSB rONE :: copyBitsFromBlob lenR 8 (oT + 1)) ++
     [.bin .sub rI rI rONE])

theorem wireByte66Step_length (lenR : Fin numRegs) (o : Nat) :
    (wireByte66Step lenR o).length = 255 := by
  simp [wireByte66Step, blobLen, iteC, wrConstSeq_length, copyBitsFromBlob_length]

/-- Path-based native serializer code for `B 66` emitting `BitCodec.encode (fitBytesN 66 ad)`
(`528` raw bits) at navigation path `π`. -/
@[expose] def wireBytesVec66SerCode (π : List Bool) (lenR : Fin numRegs) (o : Nat) :
    List (RAMInstr numRegs) :=
  navCode π ++
    ([.copy rN rX, .bin .add rN rN rONE, .const rSB 0, .const rI 66] ++
      loopC (.eq rI rZ) (o + (navCode π).length + 4) (wireByte66Step lenR))

theorem wireBytesVec66SerCode_length (π : List Bool) (lenR : Fin numRegs) (o : Nat) :
    (wireBytesVec66SerCode π lenR o).length = (navCode π).length + 261 := by
  simp [wireBytesVec66SerCode, loopC, wireByte66Step_length]

/-- Wrapped `nwSerPre`/`nwSerPost` root serializer block for `.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x)`
on `(sessPrimSpec ℓ Pt + WireG ℓ).Domain` (`[true, false]` on `.enc`, `[true, true]` on `.dec`). -/
@[expose] def wireOtccaChalSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) : List (RAMInstr numRegs) :=
  let preBits : List Bool := match g₀ with | .enc => [true, false] | .dec => [true, true]
  let tailCode : Nat → List (RAMInstr numRegs) :=
    match g₀ with
    | .enc =>
        (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).code
    | .dec =>
        (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).code
  let o1 := o + 5 + 12 * preBits.length
  let o2 := o1 + ([false] : List Bool).length * 2 + 261
  nwSerPre w regX regQ ++
    (wrConstSeq regQ preBits (o + 5) ++
      (wireBytesVec66SerCode [false] regQ o1 ++
        (tailCode o2 ++ nwSerPost regQ)))

/-- Instruction length of `wireOtccaChalSerCode`. -/
@[expose] def wireOtccaChalSerLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag) :
    Nat :=
  let tailLen : Nat :=
    match g₀ with
    | .enc =>
        (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).len
    | .dec =>
        (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).len
  5 + 24 + (2 + 261) + tailLen + 5

theorem wireOtccaChalSerCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) :
    (wireOtccaChalSerCode ℓ Pt w g₀ o).length = wireOtccaChalSerLen ℓ Pt w g₀ := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀
  · have htl := (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).code_length
      (o + 5 + 24 + 2 + 261)
    simp [wireOtccaChalSerCode, wireOtccaChalSerLen, nwSerPre, nwSerPost, wrConstSeq_length,
      wireBytesVec66SerCode_length, hnav]
    omega
  · have htl := (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).code_length
      (o + 5 + 24 + 2 + 261)
    simp [wireOtccaChalSerCode, wireOtccaChalSerLen, nwSerPre, nwSerPost, wrConstSeq_length,
      wireBytesVec66SerCode_length, hnav]
    omega

/-- Shared `.inl (.inl o)` (`fsTbl` primitive call) query-code entry on any `fsPadIface` (`pre = [false]`)
or `fsCoinPadIfaceR` (`pre = []`), using tight `66 * cap + 2 ^ 16` answer deserialization budget. -/
@[expose] def fsCovPrimCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (w : Nat) (hw : 0 < w) (n : Nat) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    (Computational.Proofs.WordRAM.Compile.ExprCompile.Gen × Nat × Nat ×
      (((atomicFsOps ℓ Pt C encT).dom o.1).denote → Nat)) :=
  match o with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr (.inl .ptEncPk), _⟩ =>
      let S0 := sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre .ptEnc rfl
      let cap := fsPrimAnsCap ℓ n .ptEnc
      let hnt := adm_noTbl (sessCodTy ℓ Pt .ptEnc) rfl
      let lS := 5 + S0.len + 5
      let lD := sLayPtDesLen w hw (sessCodTy ℓ Pt .ptEnc) hnt
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw (sessCodTy ℓ Pt .ptEnc) hnt) lS 5,
       lS + 5 + lD + 12,
       1,
       fun x =>
         let Lx := (S0.bits x).length + cap
         2 * (5 + S0.time x + 5) + Lx + 4 + (66 * cap + 2 ^ 16) + 12)
  | ⟨.inr (.inr symOp), _⟩ =>
      let S0 := sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym symOp) rfl
      let cap := fsPrimAnsCap ℓ n (.sym symOp)
      have hadm : adm ℓ Pt (sessCodTy ℓ Pt (.sym symOp)) = true := by cases symOp <;> rfl
      let hnt := adm_noTbl (sessCodTy ℓ Pt (.sym symOp)) hadm
      let lS := 5 + S0.len + 5
      let lD := sLayPtDesLen w hw (sessCodTy ℓ Pt (.sym symOp)) hnt
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw (sessCodTy ℓ Pt (.sym symOp)) hnt) lS 5,
       lS + 5 + lD + 12,
       1,
       fun x =>
         let Lx := (S0.bits x).length + cap
         2 * (5 + S0.time x + 5) + Lx + 4 + (66 * cap + 2 ^ 16) + 12)

/-- Native `QueryCode` for `pubRed` (`fsPadIface … (fsaeadPubTargetIfaceR ℓ Pt w hw)`), clamping
`FsPubG` `.nat` leaves at `2 ^ 58 - 1` via `sLayPtDesCodeCap`. -/
@[expose] def fsaeadPubQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)) where
  gQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let cap := fsPubAnsCap ℓ q g₀
        let hnt := adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
          (sLayPtDesCodeCap w hw (2 ^ 58 - 1) ((fsaeadPubTargetIface ℓ Pt).cod g₀) hnt)
          (5 + S0.len + 5) 5
    | .inr _ => fun _ _ _ => []
  lQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let hnt := adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        (5 + S0.len + 5) + 5 +
          sLayPtDesLenCap w hw (2 ^ 58 - 1) ((fsaeadPubTargetIface ℓ Pt).cod g₀) hnt + 12
    | .inr _ => 0
  rQ
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => 1
    | .inr _ => 1
  XQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => fun x =>
        let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let cap := fsPubAnsCap ℓ q g₀
        let hnt := adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        let Lx := (S0.bits x).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod g₀) hnt) w cap + 12
    | .inr _ => fun _ => 0

/-- Native `QueryCode` for `multiRed`, `multiRedAuth`, `slotSaltRed`, and `slotWireRed`
(`fsPadIface … (slotOtccaTargetIfaceR ℓ Pt w hw)`). -/
@[expose] def slotOtccaQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)) where
  gQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let cap := fsSlotAnsCap ℓ g₀
        let hnt := adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
          (sLayPtDesCode w hw ((slotOtccaTargetIface ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5
    | .inr _ => fun _ _ _ => []
  lQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let hnt := adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        (5 + S0.len + 5) + 5 + sLayPtDesLen w hw ((slotOtccaTargetIface ℓ Pt).cod g₀) hnt + 12
    | .inr _ => 0
  rQ
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => 1
    | .inr _ => 1
  XQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => fun x =>
        let S0 := slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let cap := fsSlotAnsCap ℓ g₀
        let Lx := (S0.bits x).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + (66 * cap + 2 ^ 16) + 12
    | .inr _ => fun _ => 0

/-- Native `QueryCode` for `lSaltRed` (`fsPadIface … (saltPrfTargetIfaceR ℓ Pt w hw)`). -/
@[expose] def saltPrfQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)) where
  gQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        let hnt := adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))
        codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk 2048)
          (sLayPtDesCode w hw ((saltPrfTargetIface ℓ Pt).cod g₀) hnt) (5 + S0.len + 5) 5
    | .inr _ => fun _ _ _ => []
  lQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let S0 := saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        let hnt := adm_noTbl _ (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt))
        (5 + S0.len + 5) + 5 + sLayPtDesLen w hw ((saltPrfTargetIface ℓ Pt).cod g₀) hnt + 12
    | .inr _ => 0
  rQ
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => 1
    | .inr _ => 1
  XQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => fun x =>
        let S0 := saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        let Lx := (S0.bits x).length + 2048
        2 * (5 + S0.time x + 5) + Lx + 4 + (66 * 2048 + 2 ^ 16) + 12
    | .inr _ => fun _ => 0

/-- Native `QueryCode` for `lWireRed` (`fsPadIface … (wireOtccaTargetIfaceR ℓ Pt w hw)`). -/
@[expose] def wireOtccaQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)) where
  gQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let lS := wireOtccaChalSerLen ℓ Pt w g₀
        let cap := fsWireAnsCap ℓ n g₀
        let hnt := adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        codeQueryN (wireOtccaChalSerCode ℓ Pt w g₀) (pqLenGuardBlk cap)
          (sLayPtDesCode w hw ((wireOtccaTargetIface ℓ Pt).cod g₀) hnt) lS 5
    | .inr _ => fun _ _ _ => []
  lQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) =>
        let lS := wireOtccaChalSerLen ℓ Pt w g₀
        let hnt := adm_noTbl _ (wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
        lS + 5 + sLayPtDesLen w hw ((wireOtccaTargetIface ℓ Pt).cod g₀) hnt + 12
    | .inr _ => 0
  rQ
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr _)) => 1
    | .inr _ => 1
  XQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [false] o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => fun x =>
        let cap := fsWireAnsCap ℓ n g₀
        let tailBits : Nat :=
          match g₀, x with
          | .enc, (_, hm) =>
              ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                (.prod wireSignalHdrT PlainT) (rfl : tyFlat _ = true) [true]).bits hm).length
          | .dec, (_, wc) =>
              ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13
                (.prod (B 32) U64) (rfl : tyFlat _ = true) [true]).bits wc).length
        let qLen := 2 + 528 + tailBits
        let tSer := 48 * qLen + 2 ^ 15
        let Lx := qLen + cap
        2 * tSer + Lx + 4 + (66 * cap + 2 ^ 16) + 12
    | .inr _ => fun _ => 0

/-- Native `QueryCode` for `prgRedZero` and `prgRedAuth` (`fsCoinPadIfaceR ℓ Pt C encT w hw`). -/
@[expose] def fsCoinQC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCode (fsCoinPadIfaceR ℓ Pt C encT w hw) where
  gQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [] o).1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => nomatch g₀
    | .inr _ => fun _ _ _ => []
  lQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [] o).2.1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => nomatch g₀
    | .inr _ => 0
  rQ
    | .inl (.inl _) => 1
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => nomatch g₀
    | .inr _ => 1
  XQ
    | .inl (.inl o) => (fsCovPrimCode ℓ Pt w hw n [] o).2.2.2
    | .inl (.inr (.inl s)) => nomatch s.2
    | .inl (.inr (.inr g₀)) => nomatch g₀
    | .inr _ => fun _ => 0

/-! ## 3. Bit-exact `TSerI` `SerNatOKP`, 2-stage native `RedCode2`, and `fsCompileCodeInst` -/

/-- **`nwTSerCode S0 regX` (`S0 : TSerI w enc regQ t []`) meets `SpkExtCode.SerNatOKP` with exact
bit output `bs = S0.bits v`** whenever `2 * (5 + S0.time v + 5) ≤ tS` on `P`. -/
theorem serNatOKP_of_nwTSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSerI w enc regQ t [])
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwTSerCode S0 regX o)) :
    SerNatOKP (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOK := nwTSer_serFOK (spec := spec) hw regQ_ge13 S0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_⟩
  obtain ⟨g, hg⟩ := hFOK v
  have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
  refine ⟨g, hg.mono ?_ ?_ hvB⟩
  · rintro c ⟨hpc, hR, -, hC, -, hHmax, hFit, -⟩
    exact ⟨hpc, hR, by omega, fits_mono hFit (by dsimp only; omega)⟩
  · rintro c c' ⟨_, -, hOut, hC, -, hHmax, hFit, -⟩
      ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
    have hKOut : c'.data.regs regOut = c.data.regs regOut := hK regOut serKeepN_regOut_regQ
    have hKFp : c'.data.regs regFp = c.data.regs regFp := hK regFp serKeepN_regFp_regQ
    have hKSt : c'.data.regs regSt = c.data.regs regSt := hK regSt serKeepN_regSt_regQ
    subst hws
    have hpkLen : (packBits w (S0.bits v)).length = wordsFor w (S0.bits v).length :=
      packBits_length hw (S0.bits v)
    dsimp only at hwlen
    rw [hpkLen] at hwlen
    have hlen' : c'.data.regs regLen = (S0.bits v).length := by rwa [regLen_eq_regQ]
    refine ⟨hpc', ?_, ?_, ?_, hHp, hKFp, hKSt, fun a ha => ?_⟩
    · simp only [haltOut]
      rw [hmem, hKOut, hOut, hC, hlen']
      exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp) (S0.bits v)
    · rw [hKOut, hOut, hlen']
      exact fits_mono hFit (by omega)
    · rw [hlen']
      omega
    · rw [hmem, hC, writeWords_below c.data.mem _ _ ha]

/-- 1-bit stage-1 tagged serializer for `(.sum (fsaeadRatchetCodec ℓ Pt).R .unit)` (`false :: bits r`
on `.inl r`, `[true]` on `.inr ()`, with zero trailing zero-padding). -/
@[expose] def fsRatchetPreBitTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSerI w (aEnc ℓ Pt) regQ (.sum (fsaeadRatchetCodec ℓ Pt).R .unit) [] :=
  tserUntaggedSum regQ_ge13
    (tserPrefixed regQ_ge13 [false] (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]))
    (tserPrefixed regQ_ge13 [true]
      (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [true])))

theorem fsRatchetPreBitTSer_bits_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) :
    (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl r) =
      false :: (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).bits r := rfl

theorem fsRatchetPreBitTSer_bits_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr ()) = [true] := rfl

/-- Bit-exact `chDone` `PhaseCode` (omits `serPostCode w`). -/
@[expose] def cdPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Bt Ot : Ty S) : PhaseCode where
  pre := cc.des Bt 0 ++ stStoreCode FB
  suf := cdLoadCode dst ++ (serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 4 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 4 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact `resume` `PhaseCode` (omits `serPostCode w`). -/
@[expose] def resPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Yt Rt : Ty S) : PhaseCode where
  pre := cc.des Yt 0 ++ resGlue FB
  suf := pairLoadCode dst ++ (serPreCode ++ cc.ser Rt (cc.desLen Yt + 11 + lB + 7 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := cc.tD + 11
  tSuf := 7 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact two-stage `finish` `PhaseCode` (omits `serPostCode w`). -/
@[expose] def fin2PCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Bt Yt Ot : Ty S) : PhaseCode where
  pre := cc.des (.prod Bt Yt) 0 ++ finGlue FB
  suf := finLoadCode dst ++
    (serPreCode ++ cc.ser Ot (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := cc.tD + 11
  tSuf := 3 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact `handlePre` `PhaseCode` (omits both `shift1Code` and `serPostCode w`, since
`cc.ser (.sum Rt Ct)` directly emits the 1-bit stage-1 tag via `fsRatchetPreBitTSer`). -/
@[expose] def prePCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Qt Rt Ct : Ty S) : PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := preLoadCode dst ++
    (serPreCode ++ cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 15 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact 6-phase `RedCode2` built from `initPCN`, `prePCN`, `cdPCN`, `resPCN`, `handlePCN`,
and `fin2PCN`. -/
@[expose] def nativeRC2 {S : Sig} {O : ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
    {I : ReductionDsl.Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPCN ccI FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePCN ccP FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) Cd.Q Cd.R ch
  cd := cdPCN ccC FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPCN ccR FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R
  post := handlePCN ccO FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost) Cd.Q Cd.R
  fin := fin2PCN ccF FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

/-! ### Explicit frame/heap bases and `< 1024 * n`-slope phase budgets -/

/-- Frame base `FB` above all packed phase inputs (`≤ sessQueryMaxSlot ℓ n`). -/
@[expose] def fsFB (ℓ n : ℕ) : ℕ := sessQueryMaxSlot ℓ n + 64

/-- Persistent heap base `HB` (`2 ^ 15` frame slots above `fsFB`). -/
@[expose] def fsHB (ℓ n : ℕ) : ℕ := fsFB ℓ n + 2 ^ 15

/-- Shared frame destination slot (`2 < 4` for all 1-stage and 2-stage phases). -/
@[expose] def fsDst : ℕ := 4

@[expose] def fsPubTD (ℓ n : ℕ) : ℕ := 160 * n + 2 ^ 16 * ℓ + 2 ^ 32
@[expose] def fsPubXMax (ℓ n q : ℕ) : ℕ := 480 * n + 2 ^ 20 * ℓ + 2 ^ 37 * (fsQ q + 1)
@[expose] def fsPubTS (ℓ n q : ℕ) : ℕ := 220 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)

@[expose] def fsOtherTD (ℓ n : ℕ) : ℕ := 280 * n + 2 ^ 16 * ℓ + 2 ^ 32
@[expose] def fsOtherXMax (ℓ n q : ℕ) : ℕ := 2048 * n + 2 ^ 21 * ℓ + 2 ^ 37 * (fsQ q + 1)
@[expose] def fsOtherTS (ℓ q : ℕ) : ℕ := 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)

/-- 1-stage `CodecCode` for `pubRed` (`FsG Pt ℓ`, `fsaeadPubCodec`). -/
@[expose] def fsPubCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  oneStageGameCodecCode w hw
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hnt)
    (.inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []))
    (fsPubTD ℓ n) (fsPubTS ℓ n q)

/-- 1-stage `CodecCode` for `slotSaltRed`, `lSaltRed`, `slotWireRed`, and `lWireRed`
(`SlotG Pt ℓ`, `slotOtccaCodec`). -/
@[expose] def fsSlotCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  let hnt := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  oneStageGameCodecCode w hw
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (slotOtccaCodec ℓ Pt).Q hnt)
    (.inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w))
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)

/-- Assemble the 6 per-phase `CodecCode`s of a 2-stage `FsPubG` reduction (`rIn = .unit` for
`multiRed`/`multiRedAuth`, `rIn = .prod BV256 BV256` for `prgRedZero`/`prgRedAuth`). -/
@[expose] def fsRatchet2StageRC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : RedCode2 :=
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  let tD0 : ℕ := 2 ^ 20
  let tS0 : ℕ := 2 ^ 16
  let ccI := singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw rIn hrIn)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sUnit regX)
    tD0 tS0
  let ccP := singlePhaseCodecCode
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sPre regX) (5 + sPre.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sPre regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  let ccC := singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sUnit regX)
    tD0 tS0
  let ccR := singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw .unit trivial)
    (nwTSerCode sR regX) (5 + sR.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sR regX)
    tD0 (fsOtherTS ℓ q)
  let ccO := singlePhaseCodecCode
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw _ _ _ _ _ _ hntQ)
    (nwTSerCode sR regX) (5 + sR.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sR regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  let ccF := singlePhaseCodecCode
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
    (nwTSerCode sBool regX) (5 + sBool.len + 5)
    (Computational.Proofs.WordRAM.Session.FsPhaseCodec.nwTSerCode_length sBool regX)
    tD0 tS0
  let xM := fsOtherXMax ℓ n q
  nativeRC2 E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM xM xM xM

/-- **Concrete `FsCompileCodeR` bundle for `LinkSlices.FsSlice.fs`** across all 9 FS reductions at
`B = 35` and `RAMMacros.none`. -/
@[expose] def fsCompileCodeInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : FsCompileCodeR ℓ Pt C encT w hw :=
  let idOf := idsOf idA idB
  let qR := fsQ q
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR
  let E_full := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let E_wire := fsEMF0 ℓ Pt C encT w
  let EC_pub := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw)
    (fsaeadPubQC ℓ Pt C encT w hw n q) concreteCompMapCfmCode
  let EC_slot := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_salt := asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw)
    (saltPrfQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_wire := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw)
    (wireOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let EC_coin := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw)
    (fsCoinQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  let FB := fsFB ℓ n
  let HB := fsHB ℓ n
  let ccPub := fsPubCC ℓ Pt w hw n q
  let ccSlot := fsSlotCC ℓ Pt w hw n q
  let xPub := fsPubXMax ℓ n q
  let xOth := fsOtherXMax ℓ n q
  { pubRed :=
      let RL := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) R0.pubRed)
      { B := 35
        E := E_full
        EC := EC_pub
        rc := nativeRC E_full EC_pub RL ccPub FB HB fsDst xPub xPub xPub }
    prgRedZero := fun m =>
      let RL := fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 (fsSampFn ℓ Pt w hw) (R0.prgRedZero m))
      { B := 35
        E := E_full
        EC := EC_coin
        rc := fsRatchet2StageRC (.prod BV256 BV256) ⟨trivial, trivial⟩ w hw n q E_full EC_coin RL }
    multiRed := fun la =>
      let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 (fsSampFn ℓ Pt w hw) (R0.multiRed la))
      { B := 35
        E := E_full
        EC := EC_slot
        rc := fsRatchet2StageRC .unit trivial w hw n q E_full EC_slot RL }
    slotSaltRed := fun m =>
      let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) (R0.slotSaltRed m))
      { B := 35
        E := E_full
        EC := EC_slot
        rc := nativeRC E_full EC_slot RL ccSlot FB HB fsDst xOth xOth xOth }
    lSaltRed :=
      let RL := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) R0.lSaltRed)
      { B := 35
        E := E_full
        EC := EC_salt
        rc := nativeRC E_full EC_salt RL ccSlot FB HB fsDst xOth xOth xOth }
    slotWireRed := fun m =>
      let RL := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) (R0.slotWireRed m))
      { B := 35
        E := E_full
        EC := EC_slot
        rc := nativeRC E_full EC_slot RL ccSlot FB HB fsDst xOth xOth xOth }
    lWireRed :=
      let RL := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR (fsSampFn ℓ Pt w hw) R0.lWireRed)
      { B := 35
        E := E_wire
        EC := EC_wire
        rc := nativeRC E_wire EC_wire RL ccSlot FB HB fsDst xOth xOth xOth }
    prgRedAuth := fun m =>
      let RL := fsLiftCoin2R ℓ Pt C encT w hw
        (reSampR2 (fsSampFn ℓ Pt w hw) (R0.prgRedAuth m))
      { B := 35
        E := E_full
        EC := EC_coin
        rc := fsRatchet2StageRC (.prod BV256 BV256) ⟨trivial, trivial⟩ w hw n q E_full EC_coin RL }
    multiRedAuth := fun la =>
      let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
        (reSampR2 (fsSampFn ℓ Pt w hw) (R0.multiRedAuth la))
      { B := 35
        E := E_full
        EC := EC_slot
        rc := fsRatchet2StageRC .unit trivial w hw n q E_full EC_slot RL } }

end Computational.Proofs.WordRAM.Session.FsCodeDefs
