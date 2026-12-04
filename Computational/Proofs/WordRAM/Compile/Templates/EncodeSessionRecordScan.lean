/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Bit-slice abstractions, compact clamped emitters, and 1-bit scanners for `encodeSessionRecord`

Untrusted. Provides:
1. `SliceAt`: composable packed bit-slice predicate over `(a, S)` with `SliceAt.of_blob`,
   `SliceAt.left`, `SliceAt.right`, `rdBit_of_slice`, and `rd32_of_slice`, plus `GhostState Bytes`
   bit-stream decompositions, metadata table predicates (`MkTableAt`, `RcTableAt`, `tblSize`), and
   unconditional `< 2^w` session wire length bounds.
2. `rdBitCode` (9 instructions) and `scan1BytesCode` (27 instructions, `15 * |bs| + 13` steps).
3. Compact zero-wide-bit (`SmallP N` at `15 ≤ N`) clamped emitters `emitCPack`, `emitCTagDynLen`,
   `emitCTagVar`, `emitCU32C`, `emitCI32C`, `emitCLenHdr`, and `mkBodyLenCode`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords instBitCodecList)
open _root_.ReductionDsl (partyToBool hdrT hdrOfV e2eRecordExtras ghostStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes lenField encChainKey encMessageKey encSenderChain
  encReceiverChain encodeRecordUnderExtras ofU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_length encode_eq_fl
  enc8_length)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (div_lt_wordsFor encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_lt)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode ite_true_det
  ite_false_det fits_64)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  leb_ge128 lebLen_pos lebLen_step lebLen_u32 lebLen_u64 lebLen_mod64 sext32 sext32_lt u32Fld
  u32FldLen i32Fld i32FldLen lenFld bytesFld u32Fld_length i32Fld_length lenFld_length
  lenField_eq sRem recCapBytes RecOutSt recOutSt_goto KeepScr1 constByte const32 const256
  maskMod64XACode sext32XACode lebLenCode u32FldLenCode emitCByteReg lebLen_det u32FldLen_det
  sext32XA_det)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit (leb_take_step
  leb_div_pos leb_div_end constByte_det maskMod64XA_det emitCByteReg_det flatMap_enc8_length
  keyToBytes32_length encChainKey_length encReceiverChain_eq encodeRecordUnderExtras_e2e_eq
  appendSt17_keep appendSt17_keep1 appendSt17_keep2 appReg_lt11 recOutSt_tr
  det_param_ex det_seq_ex det_ite_empty_true det_while_loop emitCFld_ite_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs execs_avoidRegs)

/-! ## 1. Composable bit-slice predicate (`SliceAt`) and `GhostState Bytes` stream layout -/

section SliceAndWire

/-- Packed bit-slice `seg` starting at bit offset `S` from word base `a` below `hp`. -/
@[expose] def SliceAt (w : Nat) (m : Nat → Nat) (a hp S : Nat) (seg : List Bool) : Prop :=
  Fits w (S + seg.length) ∧
  (∀ i, i < S + seg.length → a + i / w < hp) ∧
  (∀ i (hi : i < seg.length), sb w m a (S + i) = seg[i]'hi)

theorem SliceAt.of_blob {w hb hp p : Nat} {m : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (hblob : BlobAt w m hb hp p bs) (hf : Fits w bs.length) :
    SliceAt w m (p + 1) hp 0 bs := by
  obtain ⟨_, _, hp_top, hunp⟩ := hblob
  have hsb := (unpackWords_eq_iff_sb hw0 m (p + 1) bs).mp hunp
  refine ⟨by simpa using hf, fun i hi => ?_, fun i hi => by simpa using hsb i hi⟩
  simp only [Nat.zero_add] at hi
  have hlt := div_lt_wordsFor hw0 hi
  omega

theorem SliceAt.left {w a hp S : Nat} {m : Nat → Nat} {s1 s2 : List Bool}
    (h : SliceAt w m a hp S (s1 ++ s2)) : SliceAt w m a hp S s1 := by
  obtain ⟨hf, ha, hbs⟩ := h
  rw [List.length_append] at hf ha
  refine ⟨fits_mono hf (by omega), fun i hi => ha i (by omega), fun i hi => ?_⟩
  rw [hbs i (by rw [List.length_append]; omega), List.getElem_append_left hi]

theorem SliceAt.right {w a hp S : Nat} {m : Nat → Nat} {s1 s2 : List Bool}
    (h : SliceAt w m a hp S (s1 ++ s2)) : SliceAt w m a hp (S + s1.length) s2 := by
  obtain ⟨hf, ha, hbs⟩ := h
  rw [List.length_append] at hf ha
  refine ⟨by simpa only [Nat.add_assoc] using hf,
    fun i hi => ha i (by omega),
    fun i hi => ?_⟩
  have h1 := hbs (s1.length + i) (by rw [List.length_append]; omega)
  rw [← Nat.add_assoc] at h1
  rw [h1, List.getElem_append_right (by omega)]
  simp

theorem SliceAt.mono_hp {w a hp hp' S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hle : hp ≤ hp') : SliceAt w m a hp' S seg :=
  ⟨h.1, fun i hi => lt_of_lt_of_le (h.2.1 i hi) hle, h.2.2⟩

theorem SliceAt.ext_mem {w a hp S : Nat} {m m' : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hm : ∀ x, x < hp → m' x = m x) :
    SliceAt w m' a hp S seg := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  unfold sb
  rw [hm (a + (S + i) / w) (h.2.1 (S + i) (by omega))]
  exact h.2.2 i hi

theorem SliceAt.fits_addr1 {w a hp S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hne : 0 < seg.length) (hfh : Fits w hp) :
    Fits w (a + S / w + 1) := by
  have hlt := h.2.1 S (by omega)
  exact fits_mono hfh (by generalize a + S / w = q at hlt ⊢; omega)

theorem SliceAt.fits_addr0 {w a hp S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hne : 0 < seg.length) (hfh : Fits w hp) :
    Fits w (a + S / w) :=
  fits_mono (h.fits_addr1 hne hfh) (by omega)

theorem rdBit_of_slice {w a hp S : Nat} {m : Nat → Nat} {b : Bool}
    (h : SliceAt w m a hp S [b]) : (sb w m a S).toNat = b.toNat := by
  have hb0 := h.2.2 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
  rw [hb0]

theorem rd32_of_slice {w a hp S : Nat} {m : Nat → Nat} (hw : 64 ≤ w) (v : BitVec 32)
    (h : SliceAt w m a hp S (BitCodec.encode v)) :
    rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 32 = v.toNat := by
  have hw0 : 0 < w := by omega
  have hlen : (BitCodec.encode v).length = 32 := encode_bv_length v
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 32
  · rw [rdVal_sb hw0 m a S 32 t (by omega) ht, h.2.2 t (by rw [hlen]; exact ht)]
    simp only [BitCodec.encode, List.getElem_ofFn]
    rw [BitVec.getLsbD_eq_getElem ht, BitVec.getElem_eq_testBit_toNat]
  · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 32 (by omega)) (by omega),
      testBit_false_of_lt_pow v.isLt (by omega)]

theorem encode_pk_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  have h32 : pk.bytes.toList.length = 32 := pk.bytes.2
  change (pk.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_enc8_length, h32]

theorem encode_idKey_len (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_pk_len ik.publicKey

theorem encode_privKey_len (sk : PrivateKey) : (BitCodec.encode sk).length = 256 := by
  have h32 : sk.bytes.toList.length = 32 := sk.bytes.2
  change (sk.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_enc8_length, h32]

theorem encode_ghostState_eq (g : GhostState Bytes) :
    BitCodec.encode g =
      [partyToBool g.party] ++
      (BitCodec.encode g.session.sessionVersion ++
        (BitCodec.encode g.session.localIdentity ++
          (BitCodec.encode g.session.remoteIdentity ++
            (BitCodec.encode g.session.rootKey ++
              (BitCodec.encode g.session.previousCounter ++
                (BitCodec.encode g.session.senderChain ++
                  (BitCodec.encode g.session.receiverChains ++
                    ([g.session.pendingPreKey] ++
                      ((fl g.session.pqRatchetState ++ [false]) ++
                        (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))))))))) := by
  have hp : BitCodec.encode g.party = [partyToBool g.party] := by cases g.party <;> rfl
  have hb : BitCodec.encode g.session.pendingPreKey = [g.session.pendingPreKey] := rfl
  have hpq : BitCodec.encode g.session.pqRatchetState = fl g.session.pqRatchetState ++ [false] :=
    encode_eq_fl _
  change BitCodec.encode g.party ++
    ((BitCodec.encode g.session.sessionVersion ++
      (BitCodec.encode g.session.localIdentity ++
        (BitCodec.encode g.session.remoteIdentity ++
          (BitCodec.encode g.session.rootKey ++
            (BitCodec.encode g.session.previousCounter ++
              (BitCodec.encode g.session.senderChain ++
                (BitCodec.encode g.session.receiverChains ++
                  (BitCodec.encode g.session.pendingPreKey ++
                    BitCodec.encode g.session.pqRatchetState)))))))) ++
      (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) = _
  rw [hp, hb, hpq]
  simp only [List.append_assoc]

theorem encode_opt_none {α : Type} [BitCodec α] :
    BitCodec.encode (none : Option α) = [false] := rfl

theorem encode_opt_some {α : Type} [BitCodec α] (x : α) :
    BitCodec.encode (some x) = [true] ++ BitCodec.encode x := rfl

theorem encode_senderChain_eq (sc : SenderChain) :
    BitCodec.encode sc =
      BitCodec.encode sc.ratchetKey.publicKey ++
        (BitCodec.encode sc.ratchetKey.privateKey ++
          (BitCodec.encode sc.chainKey.key ++ BitCodec.encode sc.chainKey.index)) := by
  change (BitCodec.encode sc.ratchetKey.publicKey ++ BitCodec.encode sc.ratchetKey.privateKey) ++
    (BitCodec.encode sc.chainKey.key ++ BitCodec.encode sc.chainKey.index) = _
  simp only [List.append_assoc]

theorem encode_chainKey_eq (ck : ChainKey) :
    BitCodec.encode ck = BitCodec.encode ck.key ++ BitCodec.encode ck.index := rfl

theorem encode_receiverChain_eq (rc : ReceiverChain) :
    BitCodec.encode rc =
      BitCodec.encode rc.senderRatchetKey ++
        (BitCodec.encode rc.chainKey ++ BitCodec.encode rc.messageKeys) := rfl

theorem encode_messageKey_eq (mk : MessageKeyGenerator) :
    BitCodec.encode mk = (fl mk.seed ++ [false]) ++ BitCodec.encode mk.counter := by
  change BitCodec.encode mk.seed ++ BitCodec.encode mk.counter = _
  rw [encode_eq_fl]

theorem encode_list_nil {α : Type} [BitCodec α] :
    BitCodec.encode ([] : List α) = [false] := rfl

theorem encode_list_cons {α : Type} [BitCodec α] (x : α) (xs : List α) :
    BitCodec.encode (x :: xs) = [true] ++ (BitCodec.encode x ++ BitCodec.encode xs) := rfl

/-! ### Wire body definitions, metadata table predicates, and `< 2^w` length bound -/

@[expose] def mkWireBody (mk : MessageKeyGenerator) : List (BitVec 8) :=
  u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed

@[expose] def rcWireBody (rc : ReceiverChain) : List (BitVec 8) :=
  ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
  (match rc.chainKey with
   | none => []
   | some ck =>
     [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
       u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
  (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten

theorem lenFld_rcWireBody_eq (rc : ReceiverChain) :
    lenFld 0x3a#8 (rcWireBody rc) = lenField 7 (encReceiverChain rc) :=
  (encReceiverChain_eq rc).symm

/-- Per-`mk` 2-word metadata `[mkWireBody.length, mk.seed.length]` starting at `p`. -/
@[expose] def MkTableAt (m : Nat → Nat) : Nat → List MessageKeyGenerator → Prop
  | _, [] => True
  | p, mk :: mks =>
    m p = (mkWireBody mk).length ∧
    m (p + 1) = mk.seed.length ∧
    MkTableAt m (p + 2) mks

/-- Word count of `RcTableAt` for `rcs`: `3` words per `rc` + `2` words per `mk`. -/
@[expose] def tblSize : List ReceiverChain → Nat
  | [] => 0
  | rc :: rcs => 3 + 2 * rc.messageKeys.length + tblSize rcs

/-- Per-`rc` metadata `[rcWireBody.length, S + 1, nextPtr]` + inline `MkTableAt` starting at `p`,
where `BitCodec.encode rcs` starts at bit offset `S`. -/
@[expose] def RcTableAt (m : Nat → Nat) : Nat → Nat → List ReceiverChain → Prop
  | _, _, [] => True
  | p, S, rc :: rcs =>
    let p_next := p + 3 + 2 * rc.messageKeys.length
    let S_next := S + 1 + (BitCodec.encode rc).length
    m p = (rcWireBody rc).length ∧
    m (p + 1) = S + 1 ∧
    m (p + 2) = p_next ∧
    MkTableAt m (p + 3) rc.messageKeys ∧
    RcTableAt m p_next S_next rcs

theorem MkTableAt.ext {m m' : Nat → Nat} :
    ∀ (p : Nat) (mks : List MessageKeyGenerator),
      MkTableAt m p mks →
      (∀ x, p ≤ x → x < p + 2 * mks.length → m' x = m x) →
      MkTableAt m' p mks
  | _, [], _, _ => trivial
  | p, _ :: mks, ⟨h0, h1, hrest⟩, hm =>
    ⟨(hm p le_rfl (by simp only [List.length_cons]; omega)).trans h0,
      (hm (p + 1) (by omega) (by simp only [List.length_cons]; omega)).trans h1,
      hrest.ext (p + 2) mks (fun x hx1 hx2 =>
        hm x (by omega) (by simp only [List.length_cons]; omega))⟩

theorem RcTableAt.ext {m m' : Nat → Nat} :
    ∀ (p S : Nat) (rcs : List ReceiverChain),
      RcTableAt m p S rcs →
      (∀ x, p ≤ x → x < p + tblSize rcs → m' x = m x) →
      RcTableAt m' p S rcs
  | _, _, [], _, _ => trivial
  | p, S, rc :: rcs, ⟨h0, h1, h2, hmk, hrc⟩, hm =>
    ⟨(hm p le_rfl (by simp only [tblSize]; omega)).trans h0,
      (hm (p + 1) (by omega) (by simp only [tblSize]; omega)).trans h1,
      (hm (p + 2) (by omega) (by simp only [tblSize]; omega)).trans h2,
      hmk.ext (p + 3) rc.messageKeys (fun x hx1 hx2 =>
        hm x (by omega) (by simp only [tblSize]; omega)),
      hrc.ext (p + 3 + 2 * rc.messageKeys.length) (S + 1 + (BitCodec.encode rc).length) rcs
        (fun x hx1 hx2 => hm x (by omega) (by simp only [tblSize]; omega))⟩

private theorem two_mul_mks_le_sum :
    ∀ mks : List MessageKeyGenerator,
      2 * mks.length ≤ (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp
  | mk :: mks => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := two_mul_mks_le_sum mks
    omega

theorem tblSize_le_rcs_io :
    ∀ rcs : List ReceiverChain,
      tblSize rcs ≤
        (rcs.map fun rc =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => by simp [tblSize]
  | rc :: rcs => by
    simp only [tblSize, List.map_cons, List.sum_cons]
    have h1 := two_mul_mks_le_sum rc.messageKeys
    have h2 := tblSize_le_rcs_io rcs
    omega

theorem tblSize_le_ghostStIo (g : GhostState Bytes) :
    tblSize g.session.receiverChains ≤ ghostStIo g := by
  unfold ghostStIo
  have := tblSize_le_rcs_io g.session.receiverChains
  omega

@[expose] def sessWireBody (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) : List (BitVec 8) :=
  let st := g.session
  let isB := partyToBool g.party
  let remReg := if isB then bobR else regB
  let locReg := if isB then regB else regA
  u32Fld 0x08#8 st.sessionVersion.toNat ++
  ([0x12#8, 0x21#8, 0x05#8] ++ st.localIdentity.publicKey.bytes.toList) ++
  (match st.remoteIdentity with
   | none => []
   | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
  ([0x22#8, 0x20#8] ++ keyToBytes32 st.rootKey) ++
  u32Fld 0x28#8 st.previousCounter.toNat ++
  (match st.senderChain with
   | none => []
   | some sc =>
     [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
      0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
     ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
     ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
       u32Fld 0x08#8 sc.chainKey.index.toNat ++
       ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))) ++
  (st.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten ++
  (if st.pendingPreKey then
     let opkB := if isB then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
     let spkB := if isB then [] else i32Fld 0x18#8 spkU
     [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++
       opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
   else []) ++
  u32Fld 0x50#8 remReg ++
  u32Fld 0x58#8 locReg ++
  ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
  (if st.pendingPreKey && !isB then
     lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
   else []) ++
  bytesFld 0x7a#8 st.pqRatchetState

set_option linter.unusedSimpArgs false in
theorem lenFld_sessWireBody_eq {ℓ : Nat} {Pt : Type}
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes) :
    lenFld 0x0a#8
      (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat
        hdr.2.2.1.toNat hdr.2.2.2.2.1.toNat (hdr.2.2.2.1.map UInt32.toNat)
        ((ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8)
        ((ofU8 hdr.2.2.2.2.2).take 1568 ++
          List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8) g) =
      encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g := by
  rw [encodeRecordUnderExtras_e2e_eq (ℓ := ℓ) (Pt := Pt)]
  dsimp only
  congr 1
  unfold sessWireBody rcWireBody mkWireBody
  dsimp only
  cases hp : partyToBool g.party <;> cases hpend : g.session.pendingPreKey <;>
    (simp only [hp, hpend, Bool.false_eq_true, Bool.true_and, Bool.false_and,
       Bool.not_true, Bool.not_false, ↓reduceIte, List.nil_append, List.append_nil,
       List.cons_append, List.append_assoc, List.length_nil, Nat.add_zero]
     rfl)

private theorem mk_wire_le_half_bits (mk : MessageKeyGenerator) :
    2 * (lenFld 0x22#8 (mkWireBody mk)).length ≤ (true :: BitCodec.encode mk).length := by
  rw [List.length_cons, encode_messageKey_eq, List.length_append, List.length_append,
    fl_length, List.length_singleton, encode_bv_length, lenFld_length]
  have hctr_le : (u32Fld 0x08#8 mk.counter.toNat).length ≤ 6 := by
    rw [u32Fld_length]; unfold u32FldLen; split_ifs
    · omega
    · have := lebLen_u32 mk.counter.isLt; omega
  unfold mkWireBody bytesFld
  rcases mk.seed with _ | ⟨b0, rest⟩
  · simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    have hlt128 : (u32Fld 0x08#8 mk.counter.toNat).length % 2 ^ 64 < 128 := by omega
    have hl1 : lebLen ((u32Fld 0x08#8 mk.counter.toNat).length % 2 ^ 64) = 1 := by
      unfold lebLen; rw [leb_lt128 hlt128]; rfl
    omega
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_append, lenFld_length,
      List.length_cons]
    by_cases hsmall : rest.length ≤ 2
    · have hs_lt : (rest.length + 1) % 2 ^ 64 < 128 := by omega
      have hls : lebLen ((rest.length + 1) % 2 ^ 64) = 1 := by
        unfold lebLen; rw [leb_lt128 hs_lt]; rfl
      have hmb_lt : ((u32Fld 0x08#8 mk.counter.toNat).length +
          (1 + lebLen ((rest.length + 1) % 2 ^ 64) + (rest.length + 1))) % 2 ^ 64 < 128 := by omega
      have hlmb : lebLen (((u32Fld 0x08#8 mk.counter.toNat).length +
          (1 + lebLen ((rest.length + 1) % 2 ^ 64) + (rest.length + 1))) % 2 ^ 64) = 1 := by
        rw [lebLen, leb_lt128 hmb_lt]; rfl
      omega
    · have hls : lebLen ((rest.length + 1) % 2 ^ 64) ≤ 10 := lebLen_mod64 _
      have hlmb : lebLen (((u32Fld 0x08#8 mk.counter.toNat).length +
          (1 + lebLen ((rest.length + 1) % 2 ^ 64) + (rest.length + 1))) % 2 ^ 64) ≤ 10 :=
        lebLen_mod64 _
      omega

private theorem mks_wire_le_bits :
    ∀ mks : List MessageKeyGenerator,
      2 * (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length ≤
        (BitCodec.encode mks).length
  | [] => by simp [encode_list_nil]
  | mk :: mks => by
    rw [List.map_cons, List.flatten_cons, List.length_append, encode_list_cons,
      List.length_append, List.length_append, List.length_singleton]
    have h1 := mk_wire_le_half_bits mk
    have h2 := mks_wire_le_bits mks
    simp only [List.length_cons] at h1
    omega

private theorem rc_wire_le_half_bits (rc : ReceiverChain) :
    2 * (lenFld 0x3a#8 (rcWireBody rc)).length ≤ (true :: BitCodec.encode rc).length := by
  rw [List.length_cons, encode_receiverChain_eq, List.length_append, List.length_append,
    encode_pk_len, lenFld_length]
  have hleb : lebLen ((rcWireBody rc).length % 2 ^ 64) ≤ 10 := lebLen_mod64 _
  have hmks := mks_wire_le_bits rc.messageKeys
  have hsrk : rc.senderRatchetKey.bytes.toList.length = 32 := rc.senderRatchetKey.bytes.2
  have hrc_len : (rcWireBody rc).length ≤
      109 + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
    unfold rcWireBody
    cases rc.chainKey with
    | none =>
      simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil, hsrk]
      omega
    | some ck =>
      have hu32 : (u32Fld 0x08#8 ck.index.toNat).length ≤ 6 := by
        rw [u32Fld_length]; unfold u32FldLen; split_ifs
        · omega
        · have := lebLen_u32 ck.index.isLt; omega
      simp only [List.length_append, List.length_cons, List.length_nil, hsrk, keyToBytes32_length]
      omega
  cases hck : rc.chainKey with
  | none =>
    have hb0 : (rcWireBody rc).length =
        35 + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
      unfold rcWireBody; simp [hck, hsrk]; omega
    simp only [encode_opt_none, List.length_singleton]
    omega
  | some ck =>
    simp only [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_singleton,
      encode_bv_length]
    omega

private theorem rcs_wire_le_bits :
    ∀ rcs : List ReceiverChain,
      2 * (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length ≤
        (BitCodec.encode rcs).length
  | [] => by simp [encode_list_nil]
  | rc :: rcs => by
    rw [List.map_cons, List.flatten_cons, List.length_append, encode_list_cons,
      List.length_append, List.length_append, List.length_singleton]
    have h1 := rc_wire_le_half_bits rc
    have h2 := rcs_wire_le_bits rcs
    simp only [List.length_cons] at h1
    omega

theorem rcWireBody_length_lt {w : Nat} (hw : 64 ≤ w) (rc : ReceiverChain)
    (hrc_fits : (BitCodec.encode rc).length < 2 ^ w) :
    (rcWireBody rc).length < 2 ^ w := by
  have h := rc_wire_le_half_bits rc
  rw [lenFld_length, List.length_cons] at h
  have h2_64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  omega

set_option linter.unusedSimpArgs false in
theorem sessWireBody_length_lt {w : Nat} (hw : 64 ≤ w)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes)
    (hregA : regA < 2 ^ 32) (hregB : regB < 2 ^ 32) (hbobR : bobR < 2 ^ 32)
    (hspk : spkU < 2 ^ 32) (hpqspk : pqspkU < 2 ^ 32)
    (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hek : ek32.length = 32) (hkem : kem1568.length = 1568)
    (hg_fits : Fits w (BitCodec.encode g).length) :
    (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length < 2 ^ w := by
  have hrcs := rcs_wire_le_bits g.session.receiverChains
  have hg_len : (BitCodec.encode g.session.receiverChains).length +
      (9 * g.session.pqRatchetState.length + 1) ≤ (BitCodec.encode g).length := by
    rw [encode_ghostState_eq]
    simp only [List.length_append, fl_length, List.length_singleton]
    omega
  have hu32_le : ∀ (tag : BitVec 8) (u : Nat), u < 2 ^ 32 → (u32Fld tag u).length ≤ 6 := by
    intro tag u hu; rw [u32Fld_length]; unfold u32FldLen; split_ifs
    · omega
    · have := lebLen_u32 hu; omega
  have hver := hu32_le 0x08#8 g.session.sessionVersion.toNat g.session.sessionVersion.isLt
  have hprev := hu32_le 0x28#8 g.session.previousCounter.toNat g.session.previousCounter.isLt
  have hremR : (u32Fld 0x50#8 (if partyToBool g.party then bobR else regB)).length ≤ 6 := by
    split_ifs <;> exact hu32_le _ _ (by omega)
  have hlocR : (u32Fld 0x58#8 (if partyToBool g.party then regB else regA)).length ≤ 6 := by
    split_ifs <;> exact hu32_le _ _ (by omega)
  have hloc_id : g.session.localIdentity.publicKey.bytes.toList.length = 32 :=
    g.session.localIdentity.publicKey.bytes.2
  have hrem_id : (match g.session.remoteIdentity with
      | none => ([] : List (BitVec 8))
      | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).length ≤ 35 := by
    cases g.session.remoteIdentity with
    | none => simp
    | some r => simp [r.publicKey.bytes.2]
  have hsc : (match g.session.senderChain with
      | none => ([] : List (BitVec 8))
      | some sc =>
        [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
         0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
        ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
        ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
          u32Fld 0x08#8 sc.chainKey.index.toNat ++
          ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))).length ≤ 113 := by
    cases g.session.senderChain with
    | none => simp
    | some sc =>
      have := hu32_le 0x08#8 sc.chainKey.index.toNat sc.chainKey.index.isLt
      have hpk_l : sc.ratchetKey.publicKey.bytes.toList.length = 32 := sc.ratchetKey.publicKey.bytes.2
      have hsk_l : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.2
      simp only [List.length_append, List.length_cons, List.length_nil,
        hpk_l, hsk_l, keyToBytes32_length]
      omega
  set pendTerm : List (BitVec 8) :=
    if g.session.pendingPreKey then
      let opkB := if partyToBool g.party then []
        else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
      let spkB := if partyToBool g.party then [] else i32Fld 0x18#8 spkU
      [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++
        opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
    else []
  have hpend : pendTerm.length ≤ 54 := by
    dsimp only [pendTerm]
    split_ifs with hp1 hp2
    · simp [hek]
    · have hopk_l : (match opkOpt with
          | none => ([] : List (BitVec 8))
          | some u => 0x08#8 :: leb u).length ≤ 6 := by
        cases ho : opkOpt with
        | none => simp
        | some u =>
          simp only [List.length_cons]
          have := lebLen_u32 (hopk u ho); unfold lebLen at this; omega
      have hspk_l : (i32Fld 0x18#8 spkU).length ≤ 11 := by
        rw [i32Fld_length]; unfold i32FldLen; split_ifs
        · omega
        · have := lebLen_u64 (sext32_lt hspk); omega
      simp only [List.length_append, List.length_cons, List.length_nil, hek]
      omega
    · simp
  have hkyb : (if g.session.pendingPreKey && !partyToBool g.party then
      lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
    else []).length ≤ 1589 := by
    split_ifs
    · rw [lenFld_length]
      have := lebLen_mod64 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length
      have hpq_u := hu32_le 0x08#8 pqspkU hpqspk
      simp only [List.length_append, List.length_cons, List.length_nil, hkem] at this ⊢
      omega
    · simp
  have hpq : (bytesFld 0x7a#8 g.session.pqRatchetState).length ≤
      11 + g.session.pqRatchetState.length := by
    unfold bytesFld; split_ifs
    · simp
    · rw [lenFld_length]; have := lebLen_mod64 g.session.pqRatchetState.length; omega
  have hbody_le : (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length ≤
      (BitCodec.encode g).length / 2 + 1950 := by
    change (u32Fld 0x08#8 g.session.sessionVersion.toNat ++
      ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
      (match g.session.remoteIdentity with
       | none => []
       | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++
      u32Fld 0x28#8 g.session.previousCounter.toNat ++
      (match g.session.senderChain with
       | none => []
       | some sc =>
         [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
          0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
         ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
         ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
           u32Fld 0x08#8 sc.chainKey.index.toNat ++
           ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))) ++
      (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten ++
      pendTerm ++
      u32Fld 0x50#8 (if partyToBool g.party then bobR else regB) ++
      u32Fld 0x58#8 (if partyToBool g.party then regB else regA) ++
      ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
      (if g.session.pendingPreKey && !partyToBool g.party then
         lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
       else []) ++
      bytesFld 0x7a#8 g.session.pqRatchetState).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil, hloc_id,
      keyToBytes32_length, hek]
    omega
  have h2_64 : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hfit_nat : (BitCodec.encode g).length < 2 ^ w := hg_fits
  have h64_val : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  omega

end SliceAndWire

/-! ## 2. 1-bit reader (`rdBitCode`), 1-byte scanner (`scan1BytesCode`), and compact emitters -/

section CompactOps

/-- Read 1 bit at `(xA, xS)` into `u3` (`0` or `1`) and set `u4 := 0` (9 instructions).
Preserves all registers `< 11` and all memory; requires only `Fits w (a + S / w)`. -/
@[expose] def rdBitCode : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW,
   .bin .mod u2 xS xW,
   .bin .add u1 xA u1,
   .load u3 u1,
   .bin .and u3 u3 xMask,
   .bin .shiftRight u3 u3 u2,
   .const u4 1,
   .bin .and u3 u3 u4,
   .const u4 0]

@[expose] def scan1Body : List (RAMInstr numRegs) :=
  [.const u4 9, .bin .add xS xS u4, .const u4 1, .bin .add xE xE u4] ++ rdBitCode

@[expose] def scan1Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 13 + 2) :: (scan1Body ++ [.jump oL])

/-- Compact 27-instruction framed byte-list scanner (`15 * |bs| + 13` steps). -/
@[expose] def scan1BytesCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const xE 0] ++ rdBitCode ++ scan1Loop (o + 10) ++ [.const u4 1, .bin .add xS xS u4]

@[expose] def packBytesLE : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * packBytesLE bs

@[expose] def loadPackBytes : List (BitVec 8) → List (RAMInstr numRegs)
  | [] => [.const xA 0]
  | [b] => constByte xA b
  | b :: bs =>
    loadPackBytes bs ++ [.const u5 8, .bin .shiftLeft xA xA u5] ++
      constByte u2 b ++ [.bin .add xA xA u2]

@[expose] def emitCPackBody (oB : Nat) : List (RAMInstr numRegs) :=
  const256 u1 ++ [.bin .mod xE xA u1, .bin .div xA xA u1] ++
    emitCByteReg (oB + 6) ++
    [.const u4 1, .bin .sub xF xF u4, .const u4 0]

@[expose] def emitCPackLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 34 + 2) :: (emitCPackBody (oL + 1) ++ [.jump oL])

/-- Emit static byte list `bs` (`bs.length ≤ 8`) from packed `xA` (`loadPackBytes bs` + 36-instr loop). -/
@[expose] def emitCPack (bs : List (BitVec 8)) (o : Nat) : List (RAMInstr numRegs) :=
  let pre := loadPackBytes bs ++ [.const xF bs.length, .const u4 0]
  pre ++ emitCPackLoop (o + pre.length)

/-- Emit 2-byte `[tag, BitVec.ofNat 8 (base + u3)]` where `base + u3 < 256` (52 instructions). -/
@[expose] def emitCTagDynLen (tag : BitVec 8) (base : Nat) (o : Nat) : List (RAMInstr numRegs) :=
  constByte xA (BitVec.ofNat 8 base) ++
    [.bin .add xA xA u3, .const u5 8, .bin .shiftLeft xA xA u5] ++
    constByte u2 tag ++
    [.bin .add xA xA u2, .const xF 2, .const u4 0] ++
    emitCPackLoop (o + 16)

@[expose] def emitCTagVarStep : List (RAMInstr numRegs) :=
  [.const u1 8, .const u2 8, .bin .mul u1 u1 u2, .bin .add u1 u1 u1,
   .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2,
   .bin .mul u2 u2 u1, .bin .add xE xE u2]

@[expose] def emitCTagVarBody (oB : Nat) : List (RAMInstr numRegs) :=
  emitCByteReg oB ++
    [.const u4 1, .bin .sub u3 xF u4,
     .bin .sub u2 u4 xA, .bin .sub u2 u4 u2,
     .bin .add u2 u2 u3,
     .bin .sub xF u4 u2, .bin .sub xF u4 xF] ++
    emitCTagVarStep ++ [.const u4 0]

@[expose] def emitCTagVarLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 44 + 2) :: (emitCTagVarBody (oL + 1) ++ [.jump oL])

/-- Emit `tag :: leb xA` (`xA < 2^64`) in 53 instructions, preserving `xS` and `KeepScr1 hp`. -/
@[expose] def emitCTagVar (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  constByte xE tag ++ [.const xF 2, .const u4 0] ++ emitCTagVarLoop (o + 7)

/-- Compact `u32Fld tag xA` emitter (`56` instructions, preserves `xS` and `KeepScr1 hp`). -/
@[expose] def emitCU32C (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++ iteCode (.eq xA u1) (emitCTagVar tag (o + 2)) [] (o + 1)

/-- Compact `i32Fld tag xA` emitter (`67` instructions, preserves `xS` and `KeepScr1 hp`). -/
@[expose] def emitCI32C (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] ++ iteCode (.eq xA u1) (sext32XACode ++ emitCTagVar tag (o + 13)) [] (o + 1)

/-- Compact `tag :: leb (xA % 2^64)` length-delimited header emitter (`62` instructions). -/
@[expose] def emitCLenHdr (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  maskMod64XACode ++ emitCTagVar tag (o + 9)

/-- Compute `xF := (u32Fld 0x08 ctr ++ bytesFld 0x2a seed).length` from `u3 = ctr < 2^32` and
`xE = seed.length` (`45` instructions; preserves `xS`, `xE`, `xW`, `xMask`, `xD`, `xP`, `xB`). -/
@[expose] def mkBodyLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xA u3] ++ u32FldLenCode (o + 1) ++ [.copy xF u3, .const u1 0] ++
    iteCode (.eq xE u1)
      ([.copy xA xE] ++ maskMod64XACode ++ lebLenCode (o + 30) ++
        [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE, .bin .add xF xF u3])
      []
      (o + 19)

@[simp] theorem rdBitCode_length : rdBitCode.length = 9 := rfl
@[simp] theorem scan1Body_length : scan1Body.length = 13 := rfl
@[simp] theorem scan1Loop_length (oL : Nat) : (scan1Loop oL).length = 15 := rfl
@[simp] theorem scan1BytesCode_length (o : Nat) : (scan1BytesCode o).length = 27 := rfl
@[simp] theorem emitCPackBody_length (oB : Nat) : (emitCPackBody oB).length = 34 := rfl
@[simp] theorem emitCPackLoop_length (oL : Nat) : (emitCPackLoop oL).length = 36 := rfl
@[simp] theorem emitCTagDynLen_length (tag : BitVec 8) (base o : Nat) :
    (emitCTagDynLen tag base o).length = 52 := rfl
@[simp] theorem emitCTagVarStep_length : emitCTagVarStep.length = 11 := rfl
@[simp] theorem emitCTagVarBody_length (oB : Nat) : (emitCTagVarBody oB).length = 44 := rfl
@[simp] theorem emitCTagVarLoop_length (oL : Nat) : (emitCTagVarLoop oL).length = 46 := rfl
@[simp] theorem emitCTagVar_length (tag : BitVec 8) (o : Nat) :
    (emitCTagVar tag o).length = 53 := rfl
@[simp] theorem emitCU32C_length (tag : BitVec 8) (o : Nat) :
    (emitCU32C tag o).length = 56 := rfl
@[simp] theorem emitCI32C_length (tag : BitVec 8) (o : Nat) :
    (emitCI32C tag o).length = 67 := rfl
@[simp] theorem emitCLenHdr_length (tag : BitVec 8) (o : Nat) :
    (emitCLenHdr tag o).length = 62 := rfl
@[simp] theorem mkBodyLenCode_length (o : Nat) : (mkBodyLenCode o).length = 45 := rfl

/-! ### `SmallP N` lemmas -/

section SmallPCompact

theorem sp_rdBit {N : Nat} (hN : 15 ≤ N) : SmallP N rdBitCode := by smallP_auto

end SmallPCompact

/-! ### `DetB` specifications -/

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem rdBit_eval_eq {w : Nat} (x r : Nat) (hr : r < w) :
    (((x &&& (2 ^ w - 1)) >>> r) &&& 1) = (x.testBit r).toNat := by
  apply Nat.eq_of_testBit_eq
  intro t
  rcases t with _ | t'
  · simp only [Nat.testBit_and, show (1 : Nat).testBit 0 = true by decide, Bool.and_true,
      Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_two_pow_sub_one, hr, decide_true]
    cases x.testBit r <;> rfl
  · have hlt1 : (((x &&& (2 ^ w - 1)) >>> r) &&& 1) < 2 ^ 1 :=
      lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlt2 : (x.testBit r).toNat < 2 ^ 1 := by cases x.testBit r <;> decide
    rw [testBit_false_of_lt_pow hlt1 (by omega), testBit_false_of_lt_pow hlt2 (by omega)]

private theorem recOut_avoid {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool} {xs : List (BitVec 8)}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xB, xD, xP] code = true)
    (hm : (execs code c).data.mem = c.data.mem := by rfl) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) :=
  recOutSt_tr hR (execs_queries _ _) hm (execs_avoidRegs _ _ _ hav)

private theorem keep11_avoid {ex : List (Fin numRegs)} {code : List (RAMInstr numRegs)}
    (c : RAMCfg numRegs)
    (hav : AvoidRegs ([regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF].filter (· ∉ ex)) code = true)
    {i : Fin numRegs} (hi : i.val < 11) (hne : i ∉ ex) :
    (execs code c).data.regs i = c.data.regs i :=
  execs_avoidRegs _ _ _ hav i (List.mem_filter.mpr ⟨by
    fin_cases i <;> simp_all [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF],
    decide_eq_true hne⟩)

theorem rdBit_det (o : Nat) (hb : BlockAt p o rdBitCode) (a S : Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w)) (hfS : Fits w S) :
    DetB (spec := spec) w M p o 9
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = (sb w c.data.mem a S).toNat ∧ c'.data.regs u4 = 0)
      9 := by
  have hw0 : 0 < w := by omega
  have hr : S % w < w := Nat.mod_lt _ hw0
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) rdBitCode o hb).mono'
    (fun c ⟨hW, hM, hA, hS⟩ => by
      det_simp [rdBitCode, hW, hM, hA, hS]
      exact ⟨fits_mono hfS (Nat.div_le_self _ _), fits_mono Nat.lt_two_pow_self (le_of_lt hr),
        hfa, and_two_pow_sub_one_lt le_rfl,
        lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl),
        fits_64 hw (by decide), lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)),
        fits_64 hw (by decide)⟩)
    (fun c _ ⟨hW, hM, hA, hS⟩ _ => ⟨execs_queries _ _, rfl,
      fun i hi => keep11_avoid (ex := []) c (by decide) hi (by simp),
      by det_simp [rdBitCode, hW, hM, hA, hS]; exact rdBit_eval_eq (c.data.mem (a + S / w)) (S % w) hr,
      rfl⟩) le_rfl

private theorem fl_tag_bit1 :
    ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length),
      (fl bs ++ [false])[9 * j]'(by rw [List.length_append, fl_length]; simp; omega) = true
  | [], _, hj => by simp at hj
  | b :: bs, 0, _ => rfl
  | b :: bs, j + 1, hj => by
    have h9 : (true :: BitCodec.encode b).length = 9 := by rw [List.length_cons, enc8_length]
    have heq : fl (b :: bs) ++ [false] = (true :: BitCodec.encode b) ++ (fl bs ++ [false]) := by
      rw [fl_cons, List.append_assoc]
    simp only [heq]
    rw [List.getElem_append_right (by rw [h9]; omega)]
    have hidx : 9 * (j + 1) - (true :: BitCodec.encode b).length = 9 * j := by rw [h9]; omega
    simp only [hidx]
    exact fl_tag_bit1 bs j (by simp only [List.length_cons] at hj; omega)

private theorem fl_end_bit1 (bs : List (BitVec 8)) :
    (fl bs ++ [false])[9 * bs.length]'(by rw [List.length_append, fl_length]; simp) = false := by
  rw [List.getElem_append_right (by rw [fl_length])]
  simp [fl_length]

theorem scan1Bytes_det (o : Nat) (hb : BlockAt p o (scan1BytesCode o))
    (a S0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w)
    (hbs : ∀ i (hi : i < 9 * bs.length + 1), sb w m0 a (S0 + i) =
      (fl bs ++ [false])[i]'(by rw [List.length_append, fl_length]; simp; omega))
    (hfS_end : Fits w (S0 + 9 * bs.length + 1))
    (hfa_end : Fits w (a + (S0 + 9 * bs.length) / w)) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c.data.regs i = rs i))
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧
        c'.data.regs xS = S0 + 9 * bs.length + 1 ∧ c'.data.regs xE = bs.length ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c'.data.regs i = rs i))
      (15 * bs.length + 13) := by
  set L := bs.length
  let Base : Nat → Nat → RAMCfg numRegs → Prop := fun S j c =>
    c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xE = j ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c.data.regs i = rs i)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := L - k
    k ≤ L ∧ Base (S0 + 9 * j) j c ∧ c.data.regs u3 = (sb w m0 a (S0 + 9 * j)).toNat ∧ c.data.regs u4 = 0
  have mkRd : ∀ (oR S j k : Nat), k ≤ L → S = S0 + 9 * (L - k) → j = L - k → BlockAt p oR rdBitCode →
      DetB (spec := spec) w M p oR 9 (Base S j) (execs rdBitCode) (fun _ c' => Inv k c') 9 :=
    fun oR S j k hk hS hj hbR =>
      (rdBit_det (spec := spec) (M := M) oR hbR a S hw
        (fits_mono hfa_end (by have := Nat.div_le_div_right (c := w) (show S ≤ S0 + 9 * L by omega); omega))
        (fits_mono hfS_end (by omega))).mono'
        (Pre' := Base S j) (Q' := fun _ c' => Inv k c')
        (fun _ hc => ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩)
        (fun _ _ ⟨hq, hm, hW, hM, hA, hxS, hxE, hrs⟩ ⟨hq', hm', hK', hu3, hu4⟩ => by
          subst hS; subst hj
          exact ⟨hk, ⟨hq'.trans hq, hm'.trans hm, (hK' xW (by decide)).trans hW,
            (hK' xMask (by decide)).trans hM, (hK' xA (by decide)).trans hA,
            (hK' xS (by decide)).trans hxS, (hK' xE (by decide)).trans hxE,
            fun i hi h1 h2 => (hK' i hi).trans (hrs i hi h1 h2)⟩, by rw [hm] at hu3; exact hu3, hu4⟩) le_rfl
  have hZ : DetB (spec := spec) w M p o 1
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c.data.regs i = rs i))
      (execs [.const xE 0]) (fun _ c' => Base S0 0 c') 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left.left.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨hq, hm, hW, hM, hA, hS, hrs⟩ _ => ⟨hq, hm, hW, hM, hA, hS, rfl,
        fun i hi h1 h2 => (keep11_avoid (ex := [xE]) c (by decide) hi (by simp [h2])).trans (hrs i hi h1 h2)⟩) le_rfl
  have hPre := det_seq_ex ⟨_, hZ⟩ ⟨_, mkRd (o + 1) S0 0 L le_rfl (by simp) (by simp) hb.left.left.right⟩
    rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  have hLoop := det_while_loop (spec := spec) (w := w) (M := M) (L := 13) (T := 13) (N := L) (Inv := Inv)
    hb.left.right rfl (fun _ _ h => h.1) (fun _ _ _ hI => hI)
    (fun _ ⟨_, _, hu3, hu4⟩ => by
      simp only [Nat.sub_zero] at hu3; rw [hbs (9 * L) (by omega), fl_end_bit1] at hu3; simp [condHolds, hu3, hu4])
    (fun k _ hk ⟨_, _, hu3, hu4⟩ => by
      rw [hbs (9 * (L - (k + 1))) (by omega), fl_tag_bit1 bs (L - (k + 1)) (by omega)] at hu3
      simp [condHolds, hu3, hu4])
    (fun k hk hbB => by
      set j := L - (k + 1)
      have hj_next : L - k = j + 1 := by omega
      set S' := S0 + 9 * (j + 1)
      have hAdv : DetB (spec := spec) w M p (o + 11) 4 (Inv (k + 1))
          (execs [.const u4 9, .bin .add xS xS u4, .const u4 1, .bin .add xE xE u4])
          (fun _ c' => Base S' (j + 1) c') 4 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 11) hbB.left).mono'
          (fun _ ⟨_, ⟨_, _, _, _, _, hxS, hxE, _⟩, _, _⟩ => by
            det_simp [hxS, hxE]
            exact ⟨fits_64 hw (by decide), fits_mono hfS_end (by omega), fits_64 hw (by decide), fits_mono hfS_end (by omega)⟩)
          (fun c _ ⟨_, ⟨hq, hm, hW, hM, hA, hxS, hxE, hrs⟩, _, _⟩ _ => ⟨hq, hm, hW, hM, hA,
            by det_simp [hxS, S']; omega, by det_simp [hxE]; omega,
            fun i hi h1 h2 => (keep11_avoid (ex := [xS, xE]) c (by decide) hi (by simp [h1, h2])).trans (hrs i hi h1 h2)⟩) le_rfl
      exact det_seq_ex ⟨_, hAdv⟩ ⟨_, mkRd (o + 15) S' (j + 1) k (by omega) (by rw [hj_next]) hj_next.symm hbB.right⟩
        rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
  have hEnd : DetB (spec := spec) w M p (o + 25) 2 (Inv 0)
      (execs [.const u4 1, .bin .add xS xS u4])
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = m0 ∧
        c'.data.regs xS = S0 + 9 * bs.length + 1 ∧ c'.data.regs xE = bs.length ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c'.data.regs i = rs i)) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 25) hb.right).mono'
      (fun _ ⟨_, ⟨_, _, _, _, _, hxS, _, _⟩, _, _⟩ => by
        simp only [Nat.sub_zero] at hxS; det_simp [hxS]; exact ⟨fits_64 hw (by decide), hfS_end⟩)
      (fun c _ ⟨_, ⟨hq, hm, _, _, _, hxS, hxE, hrs⟩, _, _⟩ _ => by
        simp only [Nat.sub_zero] at hxS hxE
        exact ⟨hq, hm, by det_simp [hxS, L], by det_simp [hxE, L],
          fun i hi h1 h2 => (keep11_avoid (ex := [xS]) c (by decide) hi (by simp [h1])).trans (hrs i hi h1 h2)⟩) le_rfl
  exact det_seq_ex (det_seq_ex hPre hLoop rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
    ⟨_, hEnd⟩ rfl (by omega) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

/-! ### `emitCPack` and `emitCTagDynLen` specs -/

theorem packBytesLE_lt : ∀ (bs : List (BitVec 8)), packBytesLE bs < 256 ^ bs.length
  | [] => by simp [packBytesLE]
  | b :: bs => by
    simp only [packBytesLE, List.length_cons, Nat.pow_succ']
    have hb := b.isLt
    have ih := packBytesLE_lt bs
    omega

private theorem packBytesLE_drop_mod :
    ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length),
      (packBytesLE (bs.drop j)) % 256 = (bs[j]'hj).toNat
  | [], _, hj => by simp at hj
  | b :: _, 0, _ => by
    simp only [List.drop_zero, packBytesLE, List.getElem_cons_zero]
    have := b.isLt; omega
  | _ :: bs, j + 1, hj => by
    simp only [List.drop_succ_cons, List.getElem_cons_succ]
    exact packBytesLE_drop_mod bs j (by simp only [List.length_cons] at hj; omega)

private theorem packBytesLE_drop_div :
    ∀ (bs : List (BitVec 8)) (j : Nat), (packBytesLE (bs.drop j)) / 256 = packBytesLE (bs.drop (j + 1))
  | [], _ => by simp [packBytesLE]
  | b :: bs, 0 => by
    simp only [List.drop_zero, List.drop_succ_cons, List.drop_zero, packBytesLE]
    have := b.isLt; omega
  | _ :: bs, j + 1 => by
    simp only [List.drop_succ_cons]
    exact packBytesLE_drop_div bs j

theorem loadPackBytes_det :
    ∀ (bs : List (BitVec 8)) (o : Nat) (_ : BlockAt p o (loadPackBytes bs))
      (_ : 64 ≤ w) (_ : bs.length ≤ 8),
      ∃ g, DetB (spec := spec) w M p o (loadPackBytes bs).length
        (fun _ => True) g
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs xA = packBytesLE bs ∧
          ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
        (loadPackBytes bs).length
  | [], o, hb, hw, _ =>
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xA 0] o hb).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun c _ _ _ => ⟨rfl, rfl, rfl, fun i hi hne => keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hne])⟩) le_rfl⟩
  | [b], o, hb, hw, _ =>
    ⟨_, (constByte_det (spec := spec) (M := M) o xA b hb hw (by decide)).mono'
      (fun _ _ => trivial)
      (fun _ _ _ ⟨hq, hm, hxA, hK⟩ =>
        ⟨hq, hm, by simp [packBytesLE, hxA], fun i hi hne => hK i hne (fun h => by subst h; simp at hi)⟩) le_rfl⟩
  | b :: b2 :: rest, o, hb, hw, hlen => by
    set tail := b2 :: rest
    have htail_len : tail.length ≤ 7 := by simp only [List.length_cons] at hlen; omega
    have hpack_tail : packBytesLE tail < 256 ^ 7 :=
      lt_of_lt_of_le (packBytesLE_lt tail) (Nat.pow_le_pow_right (by norm_num) htail_len)
    have hb2 : BlockAt p (o + (loadPackBytes tail).length + 2) (constByte u2 b) := by simpa [Nat.add_assoc] using hb.left.right
    have hb3 : BlockAt p (o + (loadPackBytes tail).length + 7) [.bin .add xA xA u2] := by simpa [Nat.add_assoc] using hb.right
    obtain ⟨g0, h0⟩ := loadPackBytes_det tail o hb.left.left.left hw (by omega)
    have h1 : DetB (spec := spec) w M p (o + (loadPackBytes tail).length) 2
        (fun c => c.data.regs xA = packBytesLE tail) (execs [.const u5 8, .bin .shiftLeft xA xA u5])
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs xA = 256 * packBytesLE tail ∧
          ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hb.left.left.right).mono'
        (fun _ hxA => by
          det_simp [hxA, Nat.shiftLeft_eq]
          exact ⟨fits_64 hw (by decide), fits_64 hw (by have : 256 ^ 7 * 2 ^ 8 = (2 : Nat) ^ 64 := (by norm_num); omega)⟩)
        (fun c _ hxA _ => ⟨rfl, rfl, by det_simp [hxA, Nat.shiftLeft_eq]; omega,
          fun i hi hne => keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hne])⟩) le_rfl
    have h3 : DetB (spec := spec) w M p (o + (loadPackBytes tail).length + 7) 1
        (fun c => c.data.regs xA = 256 * packBytesLE tail ∧ c.data.regs u2 = b.toNat)
        (execs [.bin .add xA xA u2])
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs xA = packBytesLE (b :: tail) ∧
          ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hb3).mono'
        (fun _ ⟨hxA, hu2⟩ => by
          have hb_lt := b.isLt; det_simp [hxA, hu2]
          exact fits_64 hw (by have : 256 * 256 ^ 7 = (2 : Nat) ^ 64 := (by norm_num); omega))
        (fun c _ ⟨hxA, hu2⟩ _ => ⟨rfl, rfl, by det_simp [hxA, hu2, packBytesLE]; omega,
          fun i hi hne => keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hne])⟩) le_rfl
    have s012 := det_seq (det_seq h0 h1 (fun _ _ _ h => h.2.2.1))
      (constByte_det (spec := spec) (M := M) (o + (loadPackBytes tail).length + 2) u2 b hb2 hw (by decide))
      (fun _ _ _ _ => trivial)
    have s0123 := det_seq (DetB.len_eq (len' := (loadPackBytes tail).length + 7) s012 (by omega)) h3
      (fun _ _ _ ⟨⟨_, _, _, hxA1, _⟩, _, _, hu2, hK2⟩ => ⟨(hK2 xA (by decide) (by decide)).trans hxA1, hu2⟩)
    have hlen_cons : (loadPackBytes (b :: tail)).length = (loadPackBytes tail).length + 8 := by
      dsimp only [tail]; simp [loadPackBytes]
    exact ⟨_, (DetB.len_eq (len' := (loadPackBytes (b :: tail)).length) s0123 hlen_cons.symm).mono'
      (t' := (loadPackBytes (b :: tail)).length) (fun _ h => h)
      (fun _ _ _ ⟨⟨⟨⟨hq0, hm0, _, hK0⟩, hq1, hm1, _, hK1⟩, hq2, hm2, _, hK2⟩, hq3, hm3, hxA3, hK3⟩ =>
        ⟨hq3.trans (hq2.trans (hq1.trans hq0)), hm3.trans (hm2.trans (hm1.trans hm0)), hxA3,
          fun i hi hne => (hK3 i hi hne).trans ((hK2 i (fun h => by subst h; simp at hi)
            (fun h => by subst h; simp at hi)).trans ((hK1 i hi hne).trans (hK0 i hi hne)))⟩)
      (by rw [hlen_cons])⟩

theorem emitCPackLoop_det (oL : Nat) (hb : BlockAt p oL (emitCPackLoop oL))
    (fp hp : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hlen : bs.length ≤ 8)
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p oL 36
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧
        c.data.regs xA = packBytesLE bs ∧ c.data.regs xF = bs.length ∧ c.data.regs u4 = 0)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      (38 * bs.length + 1) := by
  refine det_param_ex (fun c => (fun s : Nat => c.data.mem (hp + s), c.data.regs xS))
    (fun ⟨scr0, rS⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧
      c.data.regs xA = packBytesLE bs ∧ c.data.regs xF = bs.length ∧ c.data.regs u4 = 0) ∧
      (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl, rfl⟩) (fun ⟨scr0, rS⟩ => ?_)
  set K := bs.length
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := K - k
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ bs.take j) c ∧
    c.data.regs xA = packBytesLE (bs.drop j) ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0 ∧
    (∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s) ∧ c.data.regs xS = rS
  obtain ⟨gL, hgL⟩ := det_while_loop (spec := spec) (w := w) (M := M) (L := 34) (T := 36) (N := K) (Inv := Inv)
    hb (by simp [emitCPackBody]) (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, recOutSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ ⟨_, _, _, hxF, hu4, _, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ _ ⟨_, _, _, hxF, hu4, _, _⟩ => by simp [condHolds, hxF, hu4])
    (fun k hk hbB => by
      set j := K - (k + 1)
      have hj_lt : j < bs.length := by omega
      have hj_next : K - k = j + 1 := by omega
      set v := packBytesLE (bs.drop j)
      have hv_lt : v < 2 ^ 64 := by
        have := packBytesLE_lt (bs.drop j)
        have := Nat.pow_le_pow_right (n := 256) (by norm_num) (show (bs.drop j).length ≤ 8 by simp; omega)
        have : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
        omega
      have hS0 : DetB (spec := spec) w M p (oL + 1) 6 (Inv (k + 1))
          (execs (const256 u1 ++ [.bin .mod xE xA u1, .bin .div xA xA u1]))
          (fun _ c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs.take j) c' ∧
            c'.data.regs xE = (bs[j]'hj_lt).toNat) ∧ c'.data.regs xA = packBytesLE (bs.drop (j + 1)) ∧
            c'.data.regs xF = k + 1 ∧ (∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) ∧
            c'.data.regs xS = rS) 6 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oL + 1) hbB.left.left).mono'
          (fun c ⟨_, _, hxA, _, _, _, _⟩ => by
            have hxAv : c.data.regs xA = v := hxA
            det_simp [const256, hxAv]
            have hm := Nat.mod_lt v (by decide : 0 < 256); have hd := Nat.div_le_self v 256
            and_intros <;> exact fits_64 hw (by omega))
          (fun _ _ ⟨_, hR, hxA, hxF, _, hscr, hrS⟩ _ =>
            ⟨⟨recOut_avoid hR (by decide), by det_simp [const256, hxA]; exact packBytesLE_drop_mod bs j hj_lt⟩,
              by det_simp [const256, hxA]; exact packBytesLE_drop_div bs j, hxF, hscr, hrS⟩) le_rfl
      have h01 := det_seq_ex
        (Q := fun _ c' => RecOutSt w fp hp m0 q0 isB ((xs ++ bs.take j) ++ [bs[j]'hj_lt]) c' ∧
          c'.data.regs xA = packBytesLE (bs.drop (j + 1)) ∧ c'.data.regs xF = k + 1 ∧
          (∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xS = rS)
        ⟨_, hS0⟩ (emitCByteReg_det (spec := spec) (M := M) (oL + 7) hbB.left.right fp hp m0 q0 isB
          (xs ++ bs.take j) (bs[j]'hj_lt) hw hfh) rfl le_rfl (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hxA0, hxF0, hscr0', hrS0⟩ ⟨hR1, hscr1, hA_eq, hS_eq, _, hF_eq⟩ =>
          ⟨hR1, hA_eq.trans hxA0, hF_eq.trans hxF0,
            fun s hs1 hs16 => (hscr1 s hs1 hs16).trans (hscr0' s hs1 hs16), hS_eq.trans hrS0⟩)
      have hS2 : DetB (spec := spec) w M p (oL + 32) 3
          (fun c => RecOutSt w fp hp m0 q0 isB ((xs ++ bs.take j) ++ [bs[j]'hj_lt]) c ∧
            c.data.regs xA = packBytesLE (bs.drop (j + 1)) ∧ c.data.regs xF = k + 1 ∧
            (∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s) ∧ c.data.regs xS = rS)
          (execs [.const u4 1, .bin .sub xF xF u4, .const u4 0]) (fun _ c' => Inv k c') 3 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oL + 32) hbB.right).mono'
          (fun _ ⟨_, _, hxF, _, _⟩ => by
            det_simp [hxF]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by decide)⟩)
          (fun _ _ ⟨hR1, hxA1, hxF, hscr1, hrS1⟩ _ => by
            have htk : xs ++ bs.take (K - k) = (xs ++ bs.take j) ++ [bs[j]'hj_lt] := by
              rw [hj_next, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.append_assoc]
            exact ⟨by omega, by rw [htk]; exact recOut_avoid hR1 (by decide),
              by rw [hj_next]; exact hxA1, by det_simp [hxF]; omega, rfl, hscr1, hrS1⟩) le_rfl
      exact det_seq_ex h01 ⟨_, hS2⟩ rfl (by omega) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
  exact ⟨gL, hgL.mono'
    (fun _ ⟨⟨hR, hxA, hxF, hu4⟩, hscr, hrS⟩ => by
      simp only [Inv, Nat.sub_self, List.take_zero, List.append_nil, List.drop_zero]
      exact ⟨le_rfl, hR, hxA, hxF, hu4, hscr, hrS⟩)
    (fun _ _ ⟨_, hscr_in, hrS_in⟩ ⟨_, hR_out, _, _, _, hscr_out, hrS_out⟩ => by
      have htake_all : bs.take K = bs := List.take_length
      simp only [Nat.sub_zero, htake_all] at hR_out
      exact ⟨hR_out, fun s hs1 hs16 => (hscr_out s hs1 hs16).trans (hscr_in s hs1 hs16).symm, hrS_out.trans hrS_in.symm⟩) le_rfl⟩

theorem emitCPack_det (bs : List (BitVec 8)) (o : Nat) (hb : BlockAt p o (emitCPack bs o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hlen : bs.length ≤ 8) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o (emitCPack bs o).length
      (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      (38 * bs.length + (loadPackBytes bs).length + 3) := by
  let pre := loadPackBytes bs ++ [.const xF bs.length, .const u4 0]
  have h1 : DetB (spec := spec) w M p (o + (loadPackBytes bs).length) 2 (fun _ => True)
      (execs [.const xF bs.length, .const u4 0])
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xF = bs.length ∧ c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hb.left.right).mono'
      (fun _ _ => ⟨fits_64 hw (by omega), fits_64 hw (by decide), trivial⟩)
      (fun c _ _ _ => ⟨rfl, rfl, rfl, rfl, fun i hi hne => keep11_avoid (ex := [xF]) c (by rfl) hi (by simp [hne])⟩) le_rfl
  obtain ⟨g0, h0⟩ := loadPackBytes_det (spec := spec) (M := M) bs o hb.left.left hw hlen
  have hPre := det_seq_ex (l := pre.length) (P1 := RecOutSt w fp hp m0 q0 isB xs)
    (Q := fun c c' => (RecOutSt w fp hp m0 q0 isB xs c' ∧
      c'.data.regs xA = packBytesLE bs ∧ c'.data.regs xF = bs.length ∧ c'.data.regs u4 = 0) ∧
      KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
    ⟨g0, h0.mono' (Pre' := RecOutSt w fp hp m0 q0 isB xs)
      (Q' := fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = packBytesLE bs ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
      (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl⟩
    ⟨_, h1⟩ (by simp [pre]) le_rfl (fun _ _ _ _ => trivial)
    (fun _ _ _ hR ⟨hq0, hm0, hxA0, hK0⟩ ⟨hq1, hm1, hxF1, hu4, hK1⟩ =>
      have hm := hm1.trans hm0
      have hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → _ = _ :=
        fun i hi hA' hF' => (hK1 i hi hF').trans (hK0 i hi hA')
      ⟨⟨⟨appendSt17_keep2 hR.1 (hq1.trans hq0) hm (by decide) (by decide) hK, (congrFun hm (hp + sRem)).trans hR.2⟩,
        (hK1 xA (by decide) (by decide)).trans hxA0, hxF1, hu4⟩,
        fun k _ _ => congrFun hm (hp + k), hK xS (by decide) (by decide) (by decide)⟩)
  exact det_seq_ex hPre
    (emitCPackLoop_det (spec := spec) (M := M) (o + pre.length) hb.right fp hp bs m0 q0 isB xs hw hlen hfh)
    (by simp [emitCPack, pre]) (by omega) (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hscr0, hS0⟩ ⟨hR', hscr1, hS1⟩ =>
      ⟨hR', fun k hk1 hk16 => (hscr1 k hk1 hk16).trans (hscr0 k hk1 hk16), hS1.trans hS0⟩)

theorem emitCTagDynLen_det (tag : BitVec 8) (base o : Nat)
    (hb : BlockAt p o (emitCTagDynLen tag base o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hbase : base + u < 256) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 52
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u3 = u) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ [tag, BitVec.ofNat 8 (base + u)]) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      100 := by
  have hbase_bv : (BitVec.ofNat 8 base).toNat = base := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum_bv : (BitVec.ofNat 8 (base + u)).toNat = base + u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase]
  have h01 := det_seq_ex
    (P1 := fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u3 = u)
    (Q := fun c c' => RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.regs xA = 256 * (base + u) ∧
      KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
    ⟨_, (constByte_det (spec := spec) (M := M) o xA (BitVec.ofNat 8 base) hb.left.left.left.left hw (by decide)).mono'
      (Pre' := fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u3 = u)
      (Q' := fun c c' => (c'.data.regs xA = base ∧ c'.data.regs u3 = u) ∧
        RecOutSt w fp hp m0 q0 isB xs c' ∧ KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      (fun _ _ => trivial)
      (fun _ _ ⟨hR, hu3⟩ ⟨hq, hm, hxA, hK⟩ =>
        ⟨⟨by rw [hbase_bv] at hxA; exact hxA, (hK u3 (by decide) (by decide)).trans hu3⟩,
          recOutSt_tr hR hq hm (fun i hi => hK i (fun h => by subst h; simp +decide at hi) (fun h => by subst h; simp +decide at hi)),
          fun k _ _ => congrFun hm (hp + k), hK xS (by decide) (by decide)⟩) le_rfl⟩
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [.bin .add xA xA u3, .const u5 8, .bin .shiftLeft xA xA u5] (o + 5) hb.left.left.left.right).mono'
      (Pre' := fun c => c.data.regs xA = base ∧ c.data.regs u3 = u)
      (Q' := fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = 256 * (base + u) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
      (fun _ ⟨hxA, hu3⟩ => by
        det_simp [hxA, hu3, Nat.shiftLeft_eq]
        exact ⟨fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
      (fun c _ ⟨hxA, hu3⟩ _ => ⟨rfl, rfl, by det_simp [hxA, hu3, Nat.shiftLeft_eq]; omega,
        fun i hi hne => keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hne])⟩) le_rfl⟩
    rfl le_rfl (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hR, hscr0, hS0⟩ ⟨hq1, hm1, hxA1, hK1⟩ =>
      ⟨⟨appendSt17_keep1 hR.1 hq1 hm1 (by decide) hK1, (congrFun hm1 (hp + sRem)).trans hR.2⟩, hxA1,
        fun k hk1 hk16 => (congrFun hm1 (hp + k)).trans (hscr0 k hk1 hk16),
        (hK1 xS (by decide) (by decide)).trans hS0⟩)
  have h012 := det_seq_ex
    (Q := fun c c' => (c'.data.regs xA = 256 * (base + u) ∧ c'.data.regs u2 = tag.toNat) ∧
      RecOutSt w fp hp m0 q0 isB xs c' ∧ KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
    h01 ⟨_, constByte_det (spec := spec) (M := M) (o + 8) u2 tag hb.left.left.right hw (by decide)⟩
    rfl le_rfl (fun _ _ _ _ => trivial)
    (fun _ _ _ _ ⟨hR, hxA, hscr, hS⟩ ⟨hq2, hm2, hu2, hK2⟩ =>
      ⟨⟨(hK2 xA (by decide) (by decide)).trans hxA, hu2⟩,
        recOutSt_tr hR hq2 hm2 (fun i hi => hK2 i (fun h => by subst h; simp +decide at hi) (fun h => by subst h; simp +decide at hi)),
        fun k hk1 hk16 => (congrFun hm2 (hp + k)).trans (hscr k hk1 hk16),
        (hK2 xS (by decide) (by decide)).trans hS⟩)
  have hPre := det_seq_ex
    (Q := fun c c' => (RecOutSt w fp hp m0 q0 isB xs c' ∧
      c'.data.regs xA = packBytesLE [tag, BitVec.ofNat 8 (base + u)] ∧
      c'.data.regs xF = 2 ∧ c'.data.regs u4 = 0) ∧ KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
    h012
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [.bin .add xA xA u2, .const xF 2, .const u4 0] (o + 13) hb.left.right).mono'
      (Pre' := fun c => c.data.regs xA = 256 * (base + u) ∧ c.data.regs u2 = tag.toNat)
      (Q' := fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = packBytesLE [tag, BitVec.ofNat 8 (base + u)] ∧
        c'.data.regs xF = 2 ∧ c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = c.data.regs i)
      (fun _ ⟨hxA, hu2⟩ => by
        have ht := tag.isLt; det_simp [hxA, hu2]
        exact ⟨fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by decide)⟩)
      (fun c _ ⟨hxA, hu2⟩ _ => ⟨rfl, rfl, by det_simp [hxA, hu2, packBytesLE, hsum_bv]; omega, rfl, rfl,
        fun i hi hA' hF' => keep11_avoid (ex := [xA, xF]) c (by decide) hi (by simp [hA', hF'])⟩) le_rfl⟩
    rfl le_rfl (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hR, hscr, hS⟩ ⟨hq3, hm3, hxA3, hxF3, hu4, hK3⟩ =>
      ⟨⟨⟨appendSt17_keep2 hR.1 hq3 hm3 (by decide) (by decide) hK3, (congrFun hm3 (hp + sRem)).trans hR.2⟩,
        hxA3, hxF3, hu4⟩, fun k hk1 hk16 => (congrFun hm3 (hp + k)).trans (hscr k hk1 hk16),
        (hK3 xS (by decide) (by decide) (by decide)).trans hS⟩)
  exact det_seq_ex hPre
    (emitCPackLoop_det (spec := spec) (M := M) (o + 16) hb.right fp hp
      [tag, BitVec.ofNat 8 (base + u)] m0 q0 isB xs hw (by simp) hfh)
    rfl (by simp) (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hscr0, hS0⟩ ⟨hR', hscr1, hS1⟩ =>
      ⟨hR', fun k hk1 hk16 => (hscr1 k hk1 hk16).trans (hscr0 k hk1 hk16), hS1.trans hS0⟩)

/-! ### `emitCTagVar`, `emitCU32C`, `emitCI32C`, `emitCLenHdr`, and `mkBodyLenCode` specs -/

private def emitCTagVarTail : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u3 xF u4,
   .bin .sub u2 u4 xA, .bin .sub u2 u4 u2,
   .bin .add u2 u2 u3,
   .bin .sub xF u4 u2, .bin .sub xF u4 xF] ++
  emitCTagVarStep ++ [.const u4 0]

private theorem emitCTagVarTail_det (oT : Nat) (hb : BlockAt p oT emitCTagVarTail)
    (v f : Nat) (hw : 64 ≤ w) (hv : v < 2 ^ 64) (hf : f = 1 ∨ f = 2) :
    DetB (spec := spec) w M p oT 19
      (fun c => c.data.regs xA = v ∧ c.data.regs xF = f) (execs emitCTagVarTail)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = v / 128 ∧
        c'.data.regs xE = v % 128 + (1 - (1 - v / 128)) * 128 ∧
        c'.data.regs xF = (if f = 2 then 1 else 1 - (1 - v)) ∧
        c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xE → i ≠ xF → c'.data.regs i = c.data.regs i)
      19 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) emitCTagVarTail oT hb).mono'
    (fun _ ⟨hxA, hxF⟩ => by
      det_simp [emitCTagVarTail, emitCTagVarStep, hxA, hxF,
        show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl]
      have h1 : 1 - (1 - v) ≤ 1 := by omega
      have h2 : 1 - (1 - v / 128) ≤ 1 := by omega
      have hmod : v % 128 < 128 := Nat.mod_lt v (by decide)
      have hdv : v / 128 ≤ v := Nat.div_le_self v 128
      and_intros <;> exact fits_64 hw (by omega))
    (fun c _ ⟨hxA, hxF⟩ _ => ⟨execs_queries _ _, rfl,
      by det_simp [emitCTagVarTail, emitCTagVarStep, hxA, hxF,
        show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl],
      by det_simp [emitCTagVarTail, emitCTagVarStep, hxA, hxF,
        show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl],
      by det_simp [emitCTagVarTail, emitCTagVarStep, hxA, hxF]; rcases hf with rfl | rfl <;> (simp; try omega),
      rfl,
      fun i hi hA' hE' hF' => keep11_avoid (ex := [xA, xE, xF]) c (by decide) hi (by simp [hA', hE', hF'])⟩) le_rfl

theorem emitCTagVar_det (tag : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCTagVar tag o))
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 53
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: leb n)) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      (48 * lebLen n + 56) := by
  refine det_param_ex (fun c => (fun s : Nat => c.data.mem (hp + s), c.data.regs xS))
    (fun ⟨scr0, rS⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) ∧
      (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl, rfl⟩) (fun ⟨scr0, rS⟩ => ?_)
  set K := lebLen n; have hK_pos : 1 ≤ K := lebLen_pos n
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) ∧
    (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    k ≤ K + 1 ∧
    (if k = K + 1 then
      RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = tag.toNat ∧ c.data.regs xA = n ∧ c.data.regs xF = 2
     else
      let j := K - k
      RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: (leb n).take j)) c ∧
      (j < K → c.data.regs xE = vbyte n j) ∧ c.data.regs xA = n / 128 ^ (j + 1) ∧
      c.data.regs xF = (if j < K then 1 else 0)) ∧
    c.data.regs u4 = 0 ∧ (∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s) ∧ c.data.regs xS = rS
  have hPre := det_seq_ex (P1 := Pre0) (Q := fun _ c' => Inv (K + 1) c')
    ⟨_, (constByte_det (spec := spec) (M := M) o xE tag hb.left.left hw (by decide)).mono'
      (Pre' := Pre0)
      (Q' := fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xE = tag.toNat ∧
        ∀ i : Fin numRegs, i ≠ xE → i ≠ u5 → c'.data.regs i = c.data.regs i)
      (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl⟩
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xF 2, .const u4 0] (o + 5) hb.left.right).mono'
      (Pre' := fun _ => True)
      (Q' := fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xF = 2 ∧ c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i)
      (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun c _ _ _ => ⟨rfl, rfl, rfl, rfl, fun i hi hne => keep11_avoid (ex := [xF]) c (by rfl) hi (by simp [hne])⟩) le_rfl⟩
    rfl le_rfl (fun _ _ _ _ => trivial)
    (fun _ _ _ ⟨⟨hR, hxA⟩, hscr, hrS⟩ ⟨hq0, hm0, hxE0, hK0⟩ ⟨hq1, hm1, hxF1, hu4, hK1⟩ =>
      have hm := hm1.trans hm0
      have hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ xE → i ≠ xF → _ = _ :=
        fun i hi hE' hF' => (hK1 i hi hF').trans (hK0 i hE' (fun h => by subst h; simp at hi))
      by simp only [Inv, ↓reduceIte]
         exact ⟨le_rfl, ⟨⟨appendSt17_keep2 hR.1 (hq1.trans hq0) hm (by decide) (by decide) hK,
             (congrFun hm (hp + sRem)).trans hR.2⟩,
           (hK1 xE (by decide) (by decide)).trans hxE0, (hK xA (by decide) (by decide) (by decide)).trans hxA, hxF1⟩,
           hu4, fun s hs1 hs16 => (congrFun hm (hp + s)).trans (hscr s hs1 hs16),
           (hK xS (by decide) (by decide) (by decide)).trans hrS⟩)
  have hLoop := det_while_loop (spec := spec) (w := w) (M := M) (L := 44) (T := 46) (N := K + 1) (Inv := Inv)
    hb.right (by simp [emitCTagVarBody]) (fun _ _ h => h.1)
    (fun _ _ pc' ⟨hk, hbr0, hu4, hscr, hrS⟩ => ⟨hk, by split_ifs at hbr0 ⊢ <;> exact ⟨recOutSt_goto pc' hbr0.1, hbr0.2⟩, hu4, hscr, hrS⟩)
    (fun _ ⟨_, hbr0, hu4, _, _⟩ => by
      simp only [show (0 : Nat) ≠ K + 1 by omega, ↓reduceIte, Nat.sub_zero, Nat.lt_irrefl] at hbr0
      simp [condHolds, hbr0.2.2.2, hu4])
    (fun k _ hk ⟨_, hbr0, hu4, _, _⟩ => by
      split_ifs at hbr0 with htop
      · simp [condHolds, hbr0.2.2.2, hu4]
      · have hj_lt : K - (k + 1) < K := by omega
        simp only [hj_lt, ↓reduceIte] at hbr0; simp [condHolds, hbr0.2.2.2, hu4])
    (fun k hk hbB => by
      have hbBT : BlockAt p (o + 33) emitCTagVarTail :=
        (show BlockAt p (o + 8) (emitCByteReg (o + 8) ++ emitCTagVarTail) by
          simpa [emitCTagVarBody, emitCTagVarTail, List.append_assoc] using hbB).right
      have mkStep : ∀ (ys : List (BitVec 8)) (bCur : BitVec 8) (v f : Nat),
          v < 2 ^ 64 → (f = 1 ∨ f = 2) →
          (∀ c, Inv (k + 1) c → RecOutSt w fp hp m0 q0 isB ys c ∧ c.data.regs xE = bCur.toNat ∧
            c.data.regs xA = v ∧ c.data.regs xF = f) →
          ∃ gB, DetB (spec := spec) w M p (o + 8) 44 (Inv (k + 1)) gB
            (fun _ c' => RecOutSt w fp hp m0 q0 isB (ys ++ [bCur]) c' ∧
              c'.data.regs xA = v / 128 ∧ c'.data.regs xE = v % 128 + (1 - (1 - v / 128)) * 128 ∧
              c'.data.regs xF = (if f = 2 then 1 else 1 - (1 - v)) ∧ c'.data.regs u4 = 0 ∧
              (∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xS = rS) 46 :=
        fun ys bCur v f hv hf hIn => by
          obtain ⟨gE, hgE⟩ := emitCByteReg_det (spec := spec) (M := M) (o + 8) hbB.left.left.left fp hp m0 q0 isB ys bCur hw hfh
          exact det_seq_ex (P1 := Inv (k + 1))
            ⟨gE, hgE.mono' (Pre' := Inv (k + 1))
              (Q' := fun c c' => RecOutSt w fp hp m0 q0 isB (ys ++ [bCur]) c' ∧ KeepScr1 hp c c' ∧
                c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
                c'.data.regs xE = bCur.toNat ∧ c'.data.regs xF = c.data.regs xF)
              (fun c hc => ⟨(hIn c hc).1, (hIn c hc).2.1⟩) (fun _ _ _ h => h) le_rfl⟩
            ⟨_, emitCTagVarTail_det (spec := spec) (M := M) (o + 33) hbBT v f hw hv hf⟩
            rfl (by omega)
            (fun c _ hc ⟨_, _, hA1, _, _, hF1⟩ => ⟨hA1.trans (hIn c hc).2.2.1, hF1.trans (hIn c hc).2.2.2⟩)
            (fun _ _ _ hc ⟨hR1, hscr1, _, hS1, _, _⟩ ⟨hq2, hm2, hxA2, hxE2, hxF2, hu4, hK2⟩ =>
              ⟨recOutSt_tr hR1 hq2 hm2 (fun i hi =>
                  hK2 i (appReg_lt11 hi) (fun h => by subst h; simp +decide at hi)
                    (fun h => by subst h; simp +decide at hi) (fun h => by subst h; simp +decide at hi)),
                hxA2, hxE2, hxF2, hu4,
                fun s hs1 hs16 => (congrFun hm2 (hp + s)).trans ((hscr1 s hs1 hs16).trans (hc.2.2.2.1 s hs1 hs16)),
                (hK2 xS (by decide) (by decide) (by decide) (by decide)).trans (hS1.trans hc.2.2.2.2)⟩)
      by_cases hk_top : k = K
      · subst hk_top
        obtain ⟨gB, hgB⟩ := mkStep xs tag n 2 hn (.inr rfl) (fun _ hc => by have h := hc.2.1; simp only [↓reduceIte] at h; exact h)
        exact ⟨gB, hgB.mono' (fun _ h => h) (fun _ _ _ ⟨hR2, hxA2, hxE2, hxF2, hu4, hscr2, hrS2⟩ => by
          simp only [Inv, show K ≠ K + 1 by omega, ↓reduceIte, Nat.sub_self, List.take_zero, Nat.zero_add,
            Nat.pow_one, show 0 < K by omega]
          exact ⟨by omega, ⟨hR2, fun _ => by rw [hxE2]; unfold vbyte; simp,
            hxA2, by simpa using hxF2⟩, hu4, hscr2, hrS2⟩) le_rfl⟩
      · have hk_lt : k < K := by omega
        set j := K - (k + 1)
        have hj_lt : j < K := by omega
        have hj_next : K - k = j + 1 := by omega
        set v := n / 128 ^ (j + 1)
        obtain ⟨gB, hgB⟩ := mkStep (xs ++ (tag :: (leb n).take j)) (BitVec.ofNat 8 (vbyte n j)) v 1
          (lt_of_le_of_lt (Nat.div_le_self _ _) hn) (.inl rfl) (fun _ hc => by
            have h := hc.2.1; simp only [show k + 1 ≠ K + 1 by omega, ↓reduceIte] at h
            have hb_eq : (BitVec.ofNat 8 (vbyte n j)).toNat = vbyte n j := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (vbyte_lt n j)]
            exact ⟨h.1, by rw [hb_eq]; exact h.2.1 hj_lt, h.2.2.1,
              by simpa [show K - (k + 1) < K by omega] using h.2.2.2⟩)
        exact ⟨gB, hgB.mono' (fun _ h => h) (fun _ _ _ ⟨hR2, hxA2, hxE2, hxF2, hu4, hscr2, hrS2⟩ => by
          have htk : xs ++ (tag :: (leb n).take (K - k)) =
              (xs ++ (tag :: (leb n).take j)) ++ [BitVec.ofNat 8 (vbyte n j)] := by
            rw [hj_next, leb_take_step hj_lt]; simp [List.append_assoc]
          have hv_div : v / 128 = n / 128 ^ (j + 2) := by dsimp only [v]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          simp only [Inv, show k ≠ K + 1 by omega, ↓reduceIte]
          refine ⟨by omega, ⟨by rwa [htk], fun _ => by rw [hj_next, hxE2]; unfold vbyte; rw [hv_div],
            by rw [hj_next, hxA2, hv_div], ?_⟩, hu4, hscr2, hrS2⟩
          rw [hj_next, hxF2]; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          by_cases hj1_lt : j + 1 < K
          · have := leb_div_pos j n hj1_lt; simp only [hj1_lt, ↓reduceIte]; omega
          · have hz : v = 0 := by dsimp only [v]; rw [show j + 1 = K by omega]; exact leb_div_end n
            simp [hj1_lt, hz]) le_rfl⟩)
  exact det_seq_ex hPre hLoop rfl (by simp; omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in, hrS_in⟩ _ ⟨_, hbr_out, _, hscr_out, hrS_out⟩ => by
      have htake_all : (leb n).take K = leb n := List.take_length
      simp only [show (0 : Nat) ≠ K + 1 by omega, ↓reduceIte, Nat.sub_zero, htake_all] at hbr_out
      exact ⟨hbr_out.1, fun s hs1 hs16 => (hscr_out s hs1 hs16).trans (hscr_in s hs1 hs16).symm,
        hrS_out.trans hrS_in.symm⟩)

theorem emitCU32C_det (tag : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCU32C tag o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 56
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ u32Fld tag u) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      305 :=
  emitCFld_ite_det hb rfl rfl (by decide) fp hp u m0 q0 isB xs (u32Fld tag u) hw
    (fun h => by simp [u32Fld, h])
    (fun hnz hbE =>
      let ⟨gV, hgV⟩ := emitCTagVar_det (spec := spec) (M := M) tag (o + 2) hbE fp hp u m0 q0 isB xs
        hw (lt_trans hu (by decide)) hfh
      have := lebLen_u32 hu
      ⟨gV, hgV.mono' (fun _ h => h) (fun _ _ _ ⟨hR, hscr, hS⟩ => ⟨by simpa [u32Fld, hnz] using hR, hscr, hS⟩) (by omega)⟩)

theorem emitCI32C_det (tag : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCI32C tag o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 67
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ i32Fld tag u) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      555 :=
  emitCFld_ite_det hb rfl rfl (by decide) fp hp u m0 q0 isB xs (i32Fld tag u) hw
    (fun h => by simp [i32Fld, h])
    (fun hnz hbE => by
      have := lebLen_u64 (sext32_lt hu)
      exact det_seq_ex
        ⟨_, (sext32XA_det (spec := spec) (M := M) (o + 2) hbE.left u hw hu).mono'
          (Pre' := fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u)
          (Q' := fun c c' => (RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.regs xA = sext32 u) ∧
            KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
          (fun _ hc => hc.2)
          (fun _ _ ⟨hR, _⟩ ⟨hq1, hm1, hxA1, hK1⟩ =>
            ⟨⟨⟨appendSt17_keep1 hR.1 hq1 hm1 (by decide) hK1, (congrFun hm1 (hp + sRem)).trans hR.2⟩, hxA1⟩,
              fun k _ _ => congrFun hm1 (hp + k), hK1 xS (by decide) (by decide)⟩) le_rfl⟩
        (emitCTagVar_det (spec := spec) (M := M) tag (o + 13) hbE.right fp hp (sext32 u) m0 q0 isB xs
          hw (sext32_lt hu) hfh)
        rfl (by omega) (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hscr0, hS0⟩ ⟨hR', hscr1, hS1⟩ =>
          ⟨by simpa [i32Fld, hnz] using hR',
            fun k hk1 hk16 => (hscr1 k hk1 hk16).trans (hscr0 k hk1 hk16), hS1.trans hS0⟩))

theorem emitCLenHdr_det (tag : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCLenHdr tag o))
    (fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 62
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = L) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: leb (L % 2 ^ 64))) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      546 := by
  have := lebLen_mod64 L
  exact det_seq_ex
    ⟨_, (maskMod64XA_det (spec := spec) (M := M) o hb.left hw).mono'
      (Pre' := fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = L)
      (Q' := fun c c1 => (RecOutSt w fp hp m0 q0 isB xs c1 ∧ c1.data.regs xA = L % 2 ^ 64) ∧
        KeepScr1 hp c c1 ∧ c1.data.regs xS = c.data.regs xS)
      (fun _ _ => trivial)
      (fun _ _ ⟨hR, hxA⟩ ⟨hq1, hm1, hxA1, hK1⟩ =>
        ⟨⟨⟨appendSt17_keep1 hR.1 hq1 hm1 (by decide) hK1, (congrFun hm1 (hp + sRem)).trans hR.2⟩,
            by rw [hxA] at hxA1; exact hxA1⟩,
          fun k _ _ => congrFun hm1 (hp + k), hK1 xS (by decide) (by decide)⟩) le_rfl⟩
    (emitCTagVar_det (spec := spec) (M := M) tag (o + 9) hb.right fp hp (L % 2 ^ 64) m0 q0 isB xs
      hw (Nat.mod_lt _ (by positivity)) hfh)
    rfl (by omega) (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hscr0, hS0⟩ ⟨hR', hscr1, hS1⟩ =>
      ⟨hR', fun k hk1 hk16 => (hscr1 k hk1 hk16).trans (hscr0 k hk1 hk16), hS1.trans hS0⟩)

theorem mkBodyLen_det (o : Nat) (hb : BlockAt p o (mkBodyLenCode o))
    (mk : MessageKeyGenerator) (hw : 64 ≤ w) (hfit : Fits w (mk.seed.length + 20)) :
    ∃ g, DetB (spec := spec) w M p o 45
      (fun c => c.data.regs u3 = mk.counter.toNat ∧ c.data.regs xE = mk.seed.length) g
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xF = (mkWireBody mk).length ∧ c'.data.regs xE = mk.seed.length ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = c.data.regs i))
      160 := by
  refine det_param_ex (fun c => (c.queries, c.data.mem, c.data.regs))
    (fun ⟨q0, m0, rs⟩ c => (c.data.regs u3 = mk.counter.toNat ∧ c.data.regs xE = mk.seed.length) ∧
      c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs = rs)
    (fun _ hc => ⟨hc, rfl, rfl, rfl⟩) (fun ⟨q0, m0, rs⟩ => ?_)
  set ctr := mk.counter.toNat; set L := mk.seed.length
  let rs2 : Fin numRegs → Nat := Function.update rs xF (u32FldLen ctr)
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    (c.data.regs u3 = ctr ∧ c.data.regs xE = L) ∧ c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs = rs
  let Mid : RAMCfg numRegs → Prop := fun c =>
    c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xF = u32FldLen ctr ∧ c.data.regs xE = L ∧ c.data.regs u1 = 0 ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c.data.regs i = rs i)
  let Post : RAMCfg numRegs → Prop := fun c' =>
    c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xF = (mkWireBody mk).length ∧ c'.data.regs xE = L ∧
    (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = rs i)
  have hctr_le : u32FldLen ctr ≤ 6 := by
    unfold u32FldLen; split_ifs
    · omega
    · have := lebLen_u32 mk.counter.isLt; dsimp only [ctr]; omega
  have h01 := det_seq_ex
    (Q := fun _ c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = u32FldLen ctr ∧
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) ∧ rs xE = L)
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy xA u3] o hb.left.left.left).mono'
      (Pre' := Pre0)
      (Q' := fun _ c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xA = ctr ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i)) ∧ rs xE = L)
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun c _ ⟨⟨hu3, hxE⟩, hq, hm, hrs⟩ _ => ⟨⟨hq, hm, hu3, fun i hi hne =>
        (keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hne])).trans (congrFun hrs i)⟩, hrs ▸ hxE⟩) le_rfl⟩
    (u32FldLen_det (spec := spec) (M := M) (o + 1) hb.left.left.right ctr m0 rs q0 hw mk.counter.isLt)
    rfl le_rfl (fun _ _ _ h => h.1) (fun _ _ _ _ h1 h2 => ⟨h2, h1.2⟩)
  have hPre := det_seq_ex (Q := fun _ c' => Mid c') h01
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy xF u3, .const u1 0] (o + 17) hb.left.right).mono'
      (Pre' := fun c => (c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u3 = u32FldLen ctr ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)) ∧ rs xE = L)
      (Q' := fun _ c' => Mid c')
      (fun _ _ => ⟨trivial, fits_64 hw (by decide), trivial⟩)
      (fun c _ ⟨⟨hq, hm, hu3, hrs1⟩, hrsE⟩ _ =>
        have hxE1 := (hrs1 xE (by decide) (by decide)).trans hrsE
        ⟨hq, hm, by det_simp [hu3], by det_simp [hxE1], rfl,
          fun i hi hA' hF' => (keep11_avoid (ex := [xF]) c (by decide) hi (by simp [hF'])).trans (hrs1 i hi hA')⟩) le_rfl⟩
    rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  have hIte := det_ite_empty_true (spec := spec) (w := w) (M := M) (lE := 24) (l := 26) (T := 82)
    (Mid := Mid) (Post := Post) hb.right rfl rfl (fun _ _ h => h) (fun _ _ h => h) (decide (L = 0))
    (fun _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.1])
    (fun ht _ ⟨hq, hm, hxF, hxE, _, hrs1⟩ =>
      have hnil : mk.seed = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true ht)
      ⟨hq, hm, by simpa [mkWireBody, hnil, bytesFld] using hxF, hxE, hrs1⟩)
    (fun hf hbE => by
      have hL0 : L ≠ 0 := by simpa using hf
      have hseed_ne : mk.seed.isEmpty = false := by
        cases hs : mk.seed with | nil => exact (hL0 (by simp [L, hs])).elim | cons _ _ => rfl
      have hleb10 := lebLen_mod64 L
      have hE01 := det_seq_ex
        (Q := fun _ c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xA = L % 2 ^ 64 ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs2 i)) ∧ rs2 xE = L)
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy xA xE] (o + 20) hbE.left.left.left).mono'
          (Pre' := Mid)
          (Q' := fun _ c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xA = L ∧
            (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs2 i)) ∧ rs2 xE = L)
          (fun _ _ => ⟨trivial, trivial⟩)
          (fun c _ ⟨hq, hm, hxF, hxE, _, hrs1⟩ _ =>
            have hrs2E : rs2 xE = L := by
              simp only [rs2, Function.update_apply, show xE ≠ xF by decide, ↓reduceIte]
              exact (hrs1 xE (by decide) (by decide) (by decide)).symm.trans hxE
            ⟨⟨hq, hm, hxE, fun i hi hA' => by
              rw [keep11_avoid (ex := [xA]) c (by decide) hi (by simp [hA'])]
              by_cases hF' : i = xF
              · subst hF'; simp [rs2, hxF]
              · simp only [rs2, Function.update_apply, hF', ↓reduceIte]; exact hrs1 i hi hA' hF'⟩, hrs2E⟩) le_rfl⟩
        ⟨_, maskMod64XA_det (spec := spec) (M := M) (o + 21) hbE.left.left.right hw⟩
        rfl le_rfl (fun _ _ _ _ => trivial)
        (fun _ _ _ _ ⟨⟨hq1, hm1, hxA1, hrs1'⟩, hrs2E⟩ ⟨hq2, hm2, hxA2, hK2⟩ =>
          ⟨⟨hq2.trans hq1, hm2.trans hm1, by rw [hxA1] at hxA2; exact hxA2,
            fun i hi hA' => (hK2 i hi hA').trans (hrs1' i hi hA')⟩, hrs2E⟩)
      have hE012 := det_seq_ex
        (Q := fun _ c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs u3 = lebLen (L % 2 ^ 64) ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs2 i)) ∧ rs2 xE = L)
        hE01 (lebLen_det (spec := spec) (M := M) (o + 30) hbE.left.right (L % 2 ^ 64) m0 rs2 q0 hw
          (Nat.mod_lt _ (by positivity))) rfl le_rfl (fun _ _ _ h => h.1) (fun _ _ _ _ h1 h2 => ⟨h2, h1.2⟩)
      exact det_seq_ex hE012
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p)
            [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE, .bin .add xF xF u3] (o + 40) hbE.right).mono'
          (Pre' := fun c => (c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs u3 = lebLen (L % 2 ^ 64) ∧
            (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs2 i)) ∧ rs2 xE = L)
          (Q' := fun _ c' => Post c')
          (fun c ⟨⟨_, _, hu3, hrs2'⟩, hrs2E⟩ => by
            have hxE_c : c.data.regs xE = L := (hrs2' xE (by decide) (by decide)).trans hrs2E
            have hxF_c : c.data.regs xF = u32FldLen ctr := by simpa [rs2] using hrs2' xF (by decide) (by decide)
            have hfitL : L + 20 < 2 ^ w := hfit
            det_simp [hu3, hxE_c, hxF_c]
            refine ⟨fits_64 hw (by decide), fits_64 hw (by omega), ?_, ?_⟩ <;> (unfold Fits; omega))
          (fun c _ ⟨⟨hq, hm, hu3, hrs2'⟩, hrs2E⟩ _ => by
            have hxE_c : c.data.regs xE = L := (hrs2' xE (by decide) (by decide)).trans hrs2E
            have hxF_c : c.data.regs xF = u32FldLen ctr := by simpa [rs2] using hrs2' xF (by decide) (by decide)
            refine ⟨hq, hm, ?_, by det_simp [hxE_c], fun i hi hA' hF' => ?_⟩
            · det_simp [hu3, hxE_c, hxF_c, mkWireBody, bytesFld, hseed_ne, Bool.false_eq_true,
                List.length_append, u32Fld_length, lenFld_length]
              dsimp only [ctr, L]; omega
            · rw [keep11_avoid (ex := [xF]) c (by decide) hi (by simp [hF'])]
              simpa [rs2, Function.update_apply, hF'] using hrs2' i hi hA') le_rfl⟩
        rfl (by simp) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)) (by decide)
  exact det_seq_ex hPre hIte rfl (by simp) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hq0, hm0, hrs0⟩ _ ⟨hq', hm', hxF', hxE', hrs'⟩ =>
      ⟨hq'.trans hq0.symm, hm'.trans hm0.symm, hxF', hxE',
        fun i hi hA' hF' => (hrs' i hi hA' hF').trans (congrFun hrs0 i).symm⟩)

end CompactOps

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
